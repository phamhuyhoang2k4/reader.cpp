#include <algorithm>
#include <arpa/inet.h>
#include <atomic>
#include <cerrno>
#include <cmath>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <dirent.h>
#include <fcntl.h>
#include <fstream>
#include <linux/input.h>
#include <linux/uinput.h>
#include <mutex>
#include <netinet/in.h>
#include <string>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/uio.h>
#include <thread>
#include <unistd.h>
#include <unordered_map>
#include <vector>

namespace Offsets {
    constexpr uintptr_t GAMEFACADE_GOT  = 0xA72E4E0;
    constexpr uintptr_t STATIC_FIELDS   = 0xB8;
    constexpr uintptr_t CUR_MATCH_GAME  = 0x8;
    constexpr uintptr_t M_MATCH         = 0x90;
    constexpr uintptr_t CAM_MGR         = 0xD8;
    constexpr uintptr_t LOCAL_PLAYER    = 0xD8;
    constexpr uintptr_t PLAYER_DICT     = 0x148;

    constexpr uintptr_t CAM_MGR_MAIN    = 0x20;
    constexpr uintptr_t CAM_NATIVE_PTR  = 0x10;
    constexpr uintptr_t CAM_VP_MATRIX   = 0x100;

    constexpr uintptr_t PLR_CACHED_PTR  = 0x10;
    constexpr uintptr_t PLR_IS_DEAD     = 0x7C;
    constexpr uintptr_t PLR_TEAM_INDEX  = 0x430;
    constexpr uintptr_t PLR_IS_BOT      = 0x4A0;

    constexpr uintptr_t UNITY_GO        = 0x30;
    constexpr uintptr_t UNITY_COMP_ARR  = 0x30;
    constexpr uintptr_t UNITY_TF_ACCESS = 0x38;
    constexpr uintptr_t UNITY_HIER_TRS  = 0x18;
}

constexpr float SCREEN_W      = 1520.0f;
constexpr float SCREEN_H      = 720.0f;
constexpr float CENTER_X      = SCREEN_W * 0.5f;
constexpr float CENTER_Y      = SCREEN_H * 0.5f;
constexpr uint16_t UDP_DATA_P = 27015;
constexpr uint16_t UDP_CTRL_P = 27016;
constexpr size_t MAX_SEND     = 12;
constexpr const char *AIM_CFG_PATH = "/data/local/tmp/ff_aim.cfg";
constexpr const char *TOUCH_DEV    = "/dev/input/event2";

struct Vec2 { float x, y; };
struct Vec3 { float x, y, z; };

struct TransformTRS {
    float px, py, pz, pw;
    float rx, ry, rz, rw;
    float sx, sy, sz, sw;
};
static_assert(sizeof(TransformTRS) == 48, "TransformTRS must be 48 bytes");

struct DictEntry24 {
    int32_t hashCode;
    int32_t next;
    uint64_t key;
    uintptr_t value;
};
static_assert(sizeof(DictEntry24) == 24, "DictEntry24 must be 24 bytes");

struct PlayerTrack {
    Vec3 last_pos{};
    Vec3 vel{};
    double last_ts = 0.0;
};

struct OverlayTarget {
    uintptr_t ptr;
    float head_x;
    float head_y;
    float feet_y;
    float box_h;
    float aim_x; // Toa do dau da cong bu don dau theo van toc 3D
    float aim_y;
    float dist;
    int is_bot;
};

struct AimConfig {
    int enabled      = 1;
    float fov        = 180.0f; // Vung giu khoa khi dich chay ngang nhanh
    float body_pad   = 24.0f;  // Do mo rong mep hop than de bat tam khi bam ban
    float gain_x     = 0.40f;  // Luc bám ngang theo huong chay
    float gain_y     = 0.54f;  // Luc keo doc len dau (manh hon de pha dinh nguc)
    float min_step   = 2.2f;   // Buoc day toi thieu de khong bi game nuot cam ung nho
    float max_step   = 48.0f;  // Buoc vuot toi da moi chu ky 8ms
    float lead_sec   = 0.065f; // Thoi gian don dau muc tieu di chuyen (65ms)
    float aim_y      = 0.06f;  // 0.06 = sat vung dau
    float fire_x     = 1251.0f;
    float fire_y     = 506.0f;
    float fire_r     = 90.0f;
    int always_on    = 0;
};

static volatile sig_atomic_t g_running = 1;
static void handle_sigint(int) { g_running = 0; }

static double now_monotonic_sec() {
    struct timespec ts{};
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return static_cast<double>(ts.tv_sec) + static_cast<double>(ts.tv_nsec) * 1e-9;
}

static uintptr_t untag_ptr(uintptr_t addr) {
    return addr & 0x00FFFFFFFFFFFFFFULL;
}

static bool is_valid_ptr(uintptr_t addr) {
    uintptr_t p = untag_ptr(addr);
    return p >= 0x10000000ULL && (p & 0x7ULL) == 0;
}

bool read_mem(pid_t pid, uintptr_t addr, void *buf, size_t size) {
    uintptr_t clean_addr = untag_ptr(addr);
    if (clean_addr < 0x10000 || !buf || size == 0) return false;
    struct iovec local  = { buf, size };
    struct iovec remote = { reinterpret_cast<void *>(clean_addr), size };
    return process_vm_readv(pid, &local, 1, &remote, 1, 0) == static_cast<ssize_t>(size);
}

template <typename T>
T read_val(pid_t pid, uintptr_t addr) {
    T val{};
    read_mem(pid, addr, &val, sizeof(T));
    return val;
}

pid_t find_pid(const char *pkg) {
    DIR *dir = opendir("/proc");
    if (!dir) return -1;
    struct dirent *ent;
    while ((ent = readdir(dir)) != nullptr) {
        int id = atoi(ent->d_name);
        if (id <= 0) continue;
        char path[64];
        snprintf(path, sizeof(path), "/proc/%d/cmdline", id);
        std::ifstream f(path);
        std::string cmd;
        if (std::getline(f, cmd, '\0') && cmd == pkg) {
            closedir(dir);
            return static_cast<pid_t>(id);
        }
    }
    closedir(dir);
    return -1;
}

uintptr_t find_module_base(pid_t pid, const char *mod_name) {
    char path[64];
    snprintf(path, sizeof(path), "/proc/%d/maps", pid);
    std::ifstream maps(path);
    std::string line;

    uintptr_t last_ro_zero = 0;
    uintptr_t fallback = 0;

    while (std::getline(maps, line)) {
        if (line.find(mod_name) == std::string::npos) continue;
        unsigned long start = 0, end = 0, offset = 0;
        char perms[8] = {0};
        if (sscanf(line.c_str(), "%lx-%lx %7s %lx", &start, &end, perms, &offset) != 4) continue;

        if (fallback == 0) fallback = static_cast<uintptr_t>(start);
        if (perms[0] == 'r' && perms[2] != 'x' && offset == 0) {
            last_ro_zero = static_cast<uintptr_t>(start);
        }
        if (perms[0] == 'r' && perms[2] == 'x') {
            if (offset == 0) return static_cast<uintptr_t>(start);
            if (last_ro_zero != 0) return last_ro_zero;
        }
    }
    return fallback;
}

static float vec3_dist(const Vec3 &a, const Vec3 &b) {
    float dx = a.x - b.x;
    float dy = a.y - b.y;
    float dz = a.z - b.z;
    return std::sqrt(dx * dx + dy * dy + dz * dz);
}

bool get_player_world_pos(pid_t pid, uintptr_t player_ptr, Vec3 &out) {
    uintptr_t cached = untag_ptr(read_val<uintptr_t>(pid, player_ptr + Offsets::PLR_CACHED_PTR));
    if (!is_valid_ptr(cached)) return false;

    uintptr_t go  = untag_ptr(read_val<uintptr_t>(pid, cached + Offsets::UNITY_GO));
    uintptr_t arr = untag_ptr(read_val<uintptr_t>(pid, go + Offsets::UNITY_COMP_ARR));
    uintptr_t tf  = untag_ptr(read_val<uintptr_t>(pid, arr + 0x08));
    if (!is_valid_ptr(tf)) return false;

    uintptr_t hierarchy = untag_ptr(read_val<uintptr_t>(pid, tf + Offsets::UNITY_TF_ACCESS));
    int32_t idx         = read_val<int32_t>(pid, tf + Offsets::UNITY_TF_ACCESS + 8);
    if (!is_valid_ptr(hierarchy) || idx < 0 || idx > 4096) return false;

    uintptr_t trs_arr = untag_ptr(read_val<uintptr_t>(pid, hierarchy + Offsets::UNITY_HIER_TRS));
    uintptr_t par_arr = untag_ptr(read_val<uintptr_t>(pid, hierarchy + Offsets::UNITY_HIER_TRS + 8));
    if (!is_valid_ptr(trs_arr) || untag_ptr(par_arr) < 0x10000000ULL) return false;

    TransformTRS cur{};
    if (!read_mem(pid, trs_arr + static_cast<uintptr_t>(idx) * sizeof(TransformTRS), &cur, sizeof(cur))) return false;
    Vec3 res = { cur.px, cur.py, cur.pz };

    int32_t parent = read_val<int32_t>(pid, par_arr + static_cast<uintptr_t>(idx) * sizeof(int32_t));
    int guard = 0;
    while (parent >= 0 && parent < 4096 && guard++ < 64) {
        TransformTRS p{};
        if (!read_mem(pid, trs_arr + static_cast<uintptr_t>(parent) * sizeof(TransformTRS), &p, sizeof(p))) break;

        Vec3 v = { res.x * p.sx, res.y * p.sy, res.z * p.sz };
        float tx = 2.0f * (p.ry * v.z - p.rz * v.y);
        float ty = 2.0f * (p.rz * v.x - p.rx * v.z);
        float tz = 2.0f * (p.rx * v.y - p.ry * v.x);

        res.x = v.x + p.rw * tx + (p.ry * tz - p.rz * ty) + p.px;
        res.y = v.y + p.rw * ty + (p.rz * tx - p.rx * tz) + p.py;
        res.z = v.z + p.rw * tz + (p.rx * ty - p.ry * tx) + p.pz;

        parent = read_val<int32_t>(pid, par_arr + static_cast<uintptr_t>(parent) * sizeof(int32_t));
    }

    if (!std::isfinite(res.x) || !std::isfinite(res.y) || !std::isfinite(res.z)) return false;
    out = res;
    return true;
}

void get_players(pid_t pid, uintptr_t matchObj, uintptr_t local_klass, std::vector<uintptr_t> &out) {
    out.clear();
    uintptr_t dict = read_val<uintptr_t>(pid, matchObj + Offsets::PLAYER_DICT);
    if (!is_valid_ptr(dict)) return;

    uintptr_t entries = read_val<uintptr_t>(pid, dict + 0x18);
    int32_t count     = read_val<int32_t>(pid, dict + 0x20);
    if (!is_valid_ptr(entries) || count <= 0 || count > 250) return;

    int32_t max_len = read_val<int32_t>(pid, entries + 0x18);
    if (max_len > 0 && count > max_len) count = max_len;

    static std::vector<DictEntry24> buf;
    buf.resize(static_cast<size_t>(count));
    if (!read_mem(pid, entries + 0x20, buf.data(), buf.size() * sizeof(DictEntry24))) return;

    for (const auto &e : buf) {
        if (e.hashCode < 0) continue;
        uintptr_t p = untag_ptr(e.value);
        if (!is_valid_ptr(p)) continue;
        if (untag_ptr(read_val<uintptr_t>(pid, p)) != local_klass) continue;
        out.push_back(p);
    }
}

bool read_camera_vp(pid_t pid, uintptr_t matchGame, float vp[16]) {
    uintptr_t cam_mgr = untag_ptr(read_val<uintptr_t>(pid, matchGame + Offsets::CAM_MGR));
    if (!is_valid_ptr(cam_mgr)) return false;
    uintptr_t cam_cs  = untag_ptr(read_val<uintptr_t>(pid, cam_mgr + Offsets::CAM_MGR_MAIN));
    if (!is_valid_ptr(cam_cs)) return false;
    uintptr_t cam_nat = untag_ptr(read_val<uintptr_t>(pid, cam_cs + Offsets::CAM_NATIVE_PTR));
    if (!is_valid_ptr(cam_nat)) return false;
    return read_mem(pid, cam_nat + Offsets::CAM_VP_MATRIX, vp, sizeof(float) * 16);
}

bool world_to_screen(const float m[16], const Vec3 &p, Vec2 &out) {
    float x = p.x * m[0] + p.y * m[4] + p.z * m[8]  + m[12];
    float y = p.x * m[1] + p.y * m[5] + p.z * m[9]  + m[13];
    float w = p.x * m[3] + p.y * m[7] + p.z * m[11] + m[15];
    if (!std::isfinite(x) || !std::isfinite(y) || !std::isfinite(w) || w <= 0.35f) return false;

    out.x = CENTER_X * (1.0f + x / w);
    out.y = CENTER_Y * (1.0f - y / w);
    return std::isfinite(out.x) && std::isfinite(out.y);
}

// Cap nhat va loc muot van toc 3D cua tung dich de tinh diem don dau
Vec3 update_velocity(std::unordered_map<uintptr_t, PlayerTrack> &tracks,
                     uintptr_t ptr, const Vec3 &pos, double now_sec) {
    auto it = tracks.find(ptr);
    if (it == tracks.end()) {
        tracks[ptr] = { pos, {0.0f, 0.0f, 0.0f}, now_sec };
        return {0.0f, 0.0f, 0.0f};
    }

    PlayerTrack &tr = it->second;
    double dt = now_sec - tr.last_ts;
    if (dt >= 0.004 && dt <= 0.25) {
        float inv_dt = static_cast<float>(1.0 / dt);
        Vec3 inst = {
            (pos.x - tr.last_pos.x) * inv_dt,
            (pos.y - tr.last_pos.y) * inv_dt,
            (pos.z - tr.last_pos.z) * inv_dt
        };
        float speed = std::sqrt(inst.x * inst.x + inst.y * inst.y + inst.z * inst.z);
        if (speed > 14.0f) {
            // Loai bo nhay toa do bat thuong (dich chuyen tuc thoi / hoi sinh)
            tr.vel = {0.0f, 0.0f, 0.0f};
        } else {
            constexpr float alpha = 0.45f;
            tr.vel.x = tr.vel.x * (1.0f - alpha) + inst.x * alpha;
            tr.vel.y = tr.vel.y * (1.0f - alpha) + inst.y * alpha;
            tr.vel.z = tr.vel.z * (1.0f - alpha) + inst.z * alpha;
        }
    } else if (dt > 0.25) {
        tr.vel = {0.0f, 0.0f, 0.0f};
    }

    tr.last_pos = pos;
    tr.last_ts  = now_sec;
    return tr.vel;
}

class UInputTouch {
    int fd_ = -1;
    int tracking_id_ = 100;
    bool active_ = false;
    float cur_x_ = 980.0f;
    float cur_y_ = 460.0f; // Dat neo thap hon tam de co 340px khoang keo len dau

    void emit(uint16_t type, uint16_t code, int32_t val) {
        struct input_event ev{};
        ev.type  = type;
        ev.code  = code;
        ev.value = val;
        (void)write(fd_, &ev, sizeof(ev));
    }

    static void landscape_to_raw(int lx, int ly, int &rx, int &ry) {
        if (lx < 0) lx = 0; else if (lx > 1519) lx = 1519;
        if (ly < 0) ly = 0; else if (ly > 719)  ly = 719;
        rx = 719 - ly;
        ry = lx;
    }

public:
    bool init() {
        fd_ = open("/dev/uinput", O_WRONLY | O_NONBLOCK);
        if (fd_ < 0) return false;

        ioctl(fd_, UI_SET_EVBIT, EV_KEY);
        ioctl(fd_, UI_SET_KEYBIT, BTN_TOUCH);
        ioctl(fd_, UI_SET_EVBIT, EV_ABS);
        ioctl(fd_, UI_SET_ABSBIT, ABS_MT_SLOT);
        ioctl(fd_, UI_SET_ABSBIT, ABS_MT_TRACKING_ID);
        ioctl(fd_, UI_SET_ABSBIT, ABS_MT_POSITION_X);
        ioctl(fd_, UI_SET_ABSBIT, ABS_MT_POSITION_Y);
        ioctl(fd_, UI_SET_PROPBIT, INPUT_PROP_DIRECT);

        struct uinput_user_dev uidev{};
        snprintf(uidev.name, UINPUT_MAX_NAME_SIZE, "ff_virt_touch");
        uidev.id.bustype = BUS_VIRTUAL;
        uidev.id.vendor  = 0x1234;
        uidev.id.product = 0x5678;
        uidev.id.version = 1;

        uidev.absmin[ABS_MT_SLOT]        = 0;
        uidev.absmax[ABS_MT_SLOT]        = 9;
        uidev.absmin[ABS_MT_TRACKING_ID] = 0;
        uidev.absmax[ABS_MT_TRACKING_ID] = 65535;
        uidev.absmin[ABS_MT_POSITION_X]  = 0;
        uidev.absmax[ABS_MT_POSITION_X]  = 719;
        uidev.absmin[ABS_MT_POSITION_Y]  = 0;
        uidev.absmax[ABS_MT_POSITION_Y]  = 1519;

        if (write(fd_, &uidev, sizeof(uidev)) != static_cast<ssize_t>(sizeof(uidev)) ||
            ioctl(fd_, UI_DEV_CREATE) < 0) {
            close(fd_);
            fd_ = -1;
            return false;
        }
        usleep(250000);
        return true;
    }

    bool is_ready() const { return fd_ >= 0; }
    bool is_active() const { return active_; }

    void touch_down(int lx, int ly) {
        if (fd_ < 0) return;
        cur_x_ = static_cast<float>(lx);
        cur_y_ = static_cast<float>(ly);
        int rx, ry;
        landscape_to_raw(lx, ly, rx, ry);
        emit(EV_ABS, ABS_MT_SLOT, 0);
        emit(EV_ABS, ABS_MT_TRACKING_ID, ++tracking_id_);
        emit(EV_ABS, ABS_MT_POSITION_X, rx);
        emit(EV_ABS, ABS_MT_POSITION_Y, ry);
        emit(EV_KEY, BTN_TOUCH, 1);
        emit(EV_SYN, SYN_REPORT, 0);
        active_ = true;
    }

    void touch_move(int lx, int ly) {
        if (fd_ < 0 || !active_) return;
        cur_x_ = static_cast<float>(lx);
        cur_y_ = static_cast<float>(ly);
        int rx, ry;
        landscape_to_raw(lx, ly, rx, ry);
        emit(EV_ABS, ABS_MT_SLOT, 0);
        emit(EV_ABS, ABS_MT_POSITION_X, rx);
        emit(EV_ABS, ABS_MT_POSITION_Y, ry);
        emit(EV_SYN, SYN_REPORT, 0);
    }

    // Giu ngon ao o nua phai (x: 780..1200, y: 100..620) de khong dung joystick trai
    void nudge(float step_x, float step_y) {
        if (fd_ < 0) return;
        if (!active_) {
            touch_down(980, 460);
        }
        float nx = cur_x_ + step_x;
        float ny = cur_y_ + step_y;
        if (nx < 780.0f || nx > 1200.0f || ny < 100.0f || ny > 620.0f) {
            touch_up();
            return;
        }
        touch_move(static_cast<int>(std::lround(nx)), static_cast<int>(std::lround(ny)));
    }

    void touch_up() {
        if (fd_ < 0 || !active_) return;
        emit(EV_ABS, ABS_MT_SLOT, 0);
        emit(EV_ABS, ABS_MT_TRACKING_ID, -1);
        emit(EV_KEY, BTN_TOUCH, 0);
        emit(EV_SYN, SYN_REPORT, 0);
        active_ = false;
    }

    void destroy() {
        if (fd_ >= 0) {
            touch_up();
            ioctl(fd_, UI_DEV_DESTROY);
            close(fd_);
            fd_ = -1;
        }
    }

    ~UInputTouch() { destroy(); }
};

class TouchMonitor {
    struct SlotState {
        bool down = false;
        bool just_down = false;
        bool is_fire_finger = false;
        int raw_x = 0;
        int raw_y = 0;
    };

    int fd_ = -1;
    std::atomic<bool> firing_{false};
    std::atomic<float> fire_x_{1251.0f};
    std::atomic<float> fire_y_{506.0f};
    std::atomic<float> fire_r_{90.0f};
    std::thread th_;
    bool started_ = false;

    void loop() {
        SlotState slots[10]{};
        int cur_slot = 0;
        struct input_event ev{};

        while (g_running && fd_ >= 0) {
            ssize_t n = read(fd_, &ev, sizeof(ev));
            if (n != static_cast<ssize_t>(sizeof(ev))) {
                if (errno == EAGAIN || errno == EINTR) {
                    usleep(2000);
                    continue;
                }
                break;
            }

            if (ev.type == EV_KEY && ev.code == BTN_TOUCH && ev.value == 0) {
                for (int i = 0; i < 10; ++i) {
                    slots[i].down = false;
                    slots[i].just_down = false;
                    slots[i].is_fire_finger = false;
                }
                firing_.store(false);
            } else if (ev.type == EV_ABS) {
                if (ev.code == ABS_MT_SLOT) {
                    if (ev.value >= 0 && ev.value < 10) cur_slot = ev.value;
                } else if (ev.code == ABS_MT_TRACKING_ID) {
                    if (ev.value >= 0) {
                        if (!slots[cur_slot].down) slots[cur_slot].just_down = true;
                        slots[cur_slot].down = true;
                    } else {
                        slots[cur_slot].down = false;
                        slots[cur_slot].just_down = false;
                        slots[cur_slot].is_fire_finger = false;
                    }
                } else if (ev.code == ABS_MT_POSITION_X) {
                    slots[cur_slot].raw_x = ev.value;
                } else if (ev.code == ABS_MT_POSITION_Y) {
                    slots[cur_slot].raw_y = ev.value;
                }
            } else if (ev.type == EV_SYN && ev.code == SYN_REPORT) {
                float fx = fire_x_.load();
                float fy = fire_y_.load();
                float fr2 = fire_r_.load();
                fr2 *= fr2;

                bool hit = false;
                for (int i = 0; i < 10; ++i) {
                    if (!slots[i].down) continue;
                    if (slots[i].just_down) {
                        float lx = static_cast<float>(slots[i].raw_y);
                        float ly = static_cast<float>(719 - slots[i].raw_x);
                        float dx = lx - fx;
                        float dy = ly - fy;
                        slots[i].is_fire_finger = (dx * dx + dy * dy <= fr2);
                        slots[i].just_down = false;
                    }
                    if (slots[i].is_fire_finger) hit = true;
                }
                firing_.store(hit);
            }
        }
    }

public:
    bool start(const char *dev_path) {
        fd_ = open(dev_path, O_RDONLY | O_NONBLOCK);
        if (fd_ < 0) return false;
        started_ = true;
        th_ = std::thread(&TouchMonitor::loop, this);
        return true;
    }

    void update_zone(float x, float y, float r) {
        fire_x_.store(x);
        fire_y_.store(y);
        fire_r_.store(r);
    }

    bool is_firing() const { return firing_.load(); }

    void stop() {
        if (fd_ >= 0) {
            close(fd_);
            fd_ = -1;
        }
        if (started_ && th_.joinable()) th_.join();
        started_ = false;
    }

    ~TouchMonitor() { stop(); }
};

class ConfigController {
    std::mutex mtx_;
    AimConfig cfg_;
    time_t last_mtime_ = 0;
    int ctrl_sock_ = -1;
    std::thread ctrl_th_;
    bool ctrl_started_ = false;

    void save_file_locked() {
        std::ofstream out(AIM_CFG_PATH, std::ios::trunc);
        if (out) {
            out << "enabled=" << cfg_.enabled << "\n"
                << "fov=" << cfg_.fov << "\n"
                << "body_pad=" << cfg_.body_pad << "\n"
                << "gain_x=" << cfg_.gain_x << "\n"
                << "gain_y=" << cfg_.gain_y << "\n"
                << "min_step=" << cfg_.min_step << "\n"
                << "max_step=" << cfg_.max_step << "\n"
                << "lead_sec=" << cfg_.lead_sec << "\n"
                << "aim_y=" << cfg_.aim_y << "\n"
                << "fire_x=" << cfg_.fire_x << "\n"
                << "fire_y=" << cfg_.fire_y << "\n"
                << "fire_r=" << cfg_.fire_r << "\n"
                << "always_on=" << cfg_.always_on << "\n";
        }
        struct stat st{};
        if (stat(AIM_CFG_PATH, &st) == 0) last_mtime_ = st.st_mtime;
    }

    void ctrl_loop() {
        char buf[256];
        while (g_running && ctrl_sock_ >= 0) {
            ssize_t n = recvfrom(ctrl_sock_, buf, sizeof(buf) - 1, 0, nullptr, nullptr);
            if (n <= 0) {
                if (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR) continue;
                break;
            }
            buf[n] = '\0';
            if (std::strncmp(buf, "CFG,", 4) == 0) {
                int en = 1;
                float fv = 180.0f, gn = 0.40f, ay = 0.06f, fx = 1251.0f, fy = 506.0f;
                if (std::sscanf(buf + 4, "%d,%f,%f,%f,%f,%f", &en, &fv, &gn, &ay, &fx, &fy) == 6) {
                    std::lock_guard<std::mutex> lk(mtx_);
                    cfg_.enabled = en ? 1 : 0;
                    cfg_.fov     = std::clamp(fv, 40.0f, 500.0f);
                    // Nhan gain tu APK va tu dong tang luc keo doc (gain_y) len 1.35x de pha dinh nguc
                    cfg_.gain_x  = std::clamp(gn, 0.08f, 0.90f);
                    cfg_.gain_y  = std::clamp(gn * 1.35f, 0.12f, 1.15f);
                    cfg_.aim_y   = std::clamp(ay, 0.0f, 0.7f);
                    cfg_.fire_x  = std::clamp(fx, 0.0f, SCREEN_W);
                    cfg_.fire_y  = std::clamp(fy, 0.0f, SCREEN_H);
                    save_file_locked();
                }
            }
        }
    }

public:
    void init_and_start_listener() {
        poll_file();
        ctrl_sock_ = socket(AF_INET, SOCK_DGRAM, 0);
        if (ctrl_sock_ >= 0) {
            int reuse = 1;
            setsockopt(ctrl_sock_, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof(reuse));
            struct timeval tv{0, 200000};
            setsockopt(ctrl_sock_, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));

            struct sockaddr_in addr{};
            addr.sin_family      = AF_INET;
            addr.sin_port        = htons(UDP_CTRL_P);
            addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            if (bind(ctrl_sock_, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) == 0) {
                ctrl_started_ = true;
                ctrl_th_ = std::thread(&ConfigController::ctrl_loop, this);
            }
        }
    }

    void poll_file() {
        struct stat st{};
        std::lock_guard<std::mutex> lk(mtx_);
        if (stat(AIM_CFG_PATH, &st) != 0) {
            if (last_mtime_ == 0) {
                save_file_locked();
                last_mtime_ = 1;
            }
            return;
        }
        if (st.st_mtime == last_mtime_) return;
        last_mtime_ = st.st_mtime;

        std::ifstream in(AIM_CFG_PATH);
        std::string line;
        while (std::getline(in, line)) {
            auto eq = line.find('=');
            if (eq == std::string::npos) continue;
            std::string k = line.substr(0, eq);
            float v = std::strtof(line.substr(eq + 1).c_str(), nullptr);
            if (k == "enabled")        cfg_.enabled   = static_cast<int>(v);
            else if (k == "fov")       cfg_.fov       = v;
            else if (k == "body_pad")  cfg_.body_pad  = v;
            else if (k == "gain")      { cfg_.gain_x = v; cfg_.gain_y = v * 1.35f; }
            else if (k == "gain_x")    cfg_.gain_x    = v;
            else if (k == "gain_y")    cfg_.gain_y    = v;
            else if (k == "min_step")  cfg_.min_step  = v;
            else if (k == "max_step")  cfg_.max_step  = v;
            else if (k == "lead_sec")  cfg_.lead_sec  = v;
            else if (k == "aim_y")     cfg_.aim_y     = v;
            else if (k == "fire_x")    cfg_.fire_x    = v;
            else if (k == "fire_y")    cfg_.fire_y    = v;
            else if (k == "fire_r")    cfg_.fire_r    = v;
            else if (k == "always_on") cfg_.always_on = static_cast<int>(v);
        }
    }

    AimConfig snapshot() {
        std::lock_guard<std::mutex> lk(mtx_);
        return cfg_;
    }

    void stop() {
        if (ctrl_sock_ >= 0) {
            close(ctrl_sock_);
            ctrl_sock_ = -1;
        }
        if (ctrl_started_ && ctrl_th_.joinable()) ctrl_th_.join();
        ctrl_started_ = false;
    }

    ~ConfigController() { stop(); }
};

int run_find_fire() {
    int fd = open(TOUCH_DEV, O_RDONLY);
    if (fd < 0) return 1;
    printf("[+] Hay CHAM dung vao nut ban trong game (Ctrl+C de thoat)...\n");
    fflush(stdout);

    int raw_x = 0, raw_y = 0;
    bool down = false;
    struct input_event ev{};
    while (g_running && read(fd, &ev, sizeof(ev)) == static_cast<ssize_t>(sizeof(ev))) {
        if (ev.type == EV_ABS) {
            if (ev.code == ABS_MT_TRACKING_ID) down = (ev.value >= 0);
            else if (ev.code == ABS_MT_POSITION_X) raw_x = ev.value;
            else if (ev.code == ABS_MT_POSITION_Y) raw_y = ev.value;
        } else if (ev.type == EV_SYN && ev.code == SYN_REPORT && down) {
            printf("  Toa do ngang (1520x720): fire_x=%d | fire_y=%d\n", raw_y, 719 - raw_x);
            fflush(stdout);
        }
    }
    close(fd);
    return 0;
}

int run_uinput_test() {
    UInputTouch touch;
    if (!touch.init()) return 1;
    sleep(2);
    int start_x = 980, start_y = 460;
    touch.touch_down(start_x, start_y);
    for (int i = 1; i <= 25; ++i) {
        touch.touch_move(start_x + i * 10, start_y);
        usleep(8000);
    }
    touch.touch_up();
    sleep(1);
    touch.destroy();
    return 0;
}

int run_udp_listener() {
    int sock = socket(AF_INET, SOCK_DGRAM, 0);
    if (sock < 0) return 1;
    int reuse = 1;
    setsockopt(sock, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof(reuse));
    struct timeval tv{5, 0};
    setsockopt(sock, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));

    struct sockaddr_in addr{};
    addr.sin_family      = AF_INET;
    addr.sin_port        = htons(UDP_DATA_P);
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (bind(sock, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) < 0) {
        close(sock);
        return 1;
    }

    char buf[2048];
    for (int i = 1; i <= 3; ++i) {
        ssize_t n = recvfrom(sock, buf, sizeof(buf) - 1, 0, nullptr, nullptr);
        if (n <= 0) {
            close(sock);
            return 1;
        }
        buf[n] = '\0';
        printf("\n--- GOI #%d (%zd bytes) ---\n%s", i, n, buf);
        usleep(150000);
    }
    close(sock);
    return 0;
}

int main(int argc, char **argv) {
    signal(SIGINT, handle_sigint);
    signal(SIGTERM, handle_sigint);

    if (argc > 1 && std::strcmp(argv[1], "--listen") == 0)     return run_udp_listener();
    if (argc > 1 && std::strcmp(argv[1], "--test-swipe") == 0) return run_uinput_test();
    if (argc > 1 && std::strcmp(argv[1], "--find-fire") == 0)  return run_find_fire();

    pid_t pid = find_pid("com.dts.freefireth");
    if (pid <= 0) return 1;

    uintptr_t base = find_module_base(pid, "libil2cpp.so");
    uint32_t magic = 0;
    if (base == 0 || !read_mem(pid, base, &magic, sizeof(magic)) || magic != 0x464C457F) return 1;

    uintptr_t slot    = read_val<uintptr_t>(pid, base + Offsets::GAMEFACADE_GOT);
    uintptr_t cls     = read_val<uintptr_t>(pid, slot);
    uintptr_t statics = is_valid_ptr(cls) ? read_val<uintptr_t>(pid, cls + Offsets::STATIC_FIELDS) : 0;
    if (!is_valid_ptr(statics) && is_valid_ptr(slot)) {
        statics = read_val<uintptr_t>(pid, slot + Offsets::STATIC_FIELDS);
    }
    if (!is_valid_ptr(statics)) return 1;

    int sock = socket(AF_INET, SOCK_DGRAM, 0);
    if (sock < 0) return 1;

    struct sockaddr_in dst{};
    dst.sin_family      = AF_INET;
    dst.sin_port        = htons(UDP_DATA_P);
    dst.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    ConfigController cfg_ctrl;
    cfg_ctrl.init_and_start_listener();
    AimConfig aim_cfg = cfg_ctrl.snapshot();

    UInputTouch virt_touch;
    virt_touch.init();

    TouchMonitor touch_mon;
    touch_mon.update_zone(aim_cfg.fire_x, aim_cfg.fire_y, aim_cfg.fire_r);
    touch_mon.start(TOUCH_DEV);

    char packet[1024];
    std::vector<uintptr_t> raw_players;
    std::vector<OverlayTarget> visible;
    std::unordered_map<uintptr_t, PlayerTrack> vel_tracks;
    raw_players.reserve(64);
    visible.reserve(32);

    uintptr_t locked_plr = 0;
    uint64_t tick = 0;

    while (g_running) {
        if (kill(pid, 0) != 0) break;
        ++tick;

        double now_sec = now_monotonic_sec();

        if (tick % 120 == 0) {
            cfg_ctrl.poll_file();
            // Don rac cac muc tieu khong con xuat hien qua 1.5 giay
            for (auto it = vel_tracks.begin(); it != vel_tracks.end(); ) {
                if (now_sec - it->second.last_ts > 1.5) it = vel_tracks.erase(it);
                else ++it;
            }
        }
        aim_cfg = cfg_ctrl.snapshot();
        touch_mon.update_zone(aim_cfg.fire_x, aim_cfg.fire_y, aim_cfg.fire_r);

        uintptr_t matchGame = read_val<uintptr_t>(pid, statics + Offsets::CUR_MATCH_GAME);
        uintptr_t matchObj  = is_valid_ptr(matchGame) ? read_val<uintptr_t>(pid, matchGame + Offsets::M_MATCH) : 0;
        uintptr_t localPlr  = is_valid_ptr(matchObj)  ? untag_ptr(read_val<uintptr_t>(pid, matchObj + Offsets::LOCAL_PLAYER)) : 0;

        visible.clear();
        Vec3 my_pos{};
        float vp[16]{};

        if (is_valid_ptr(localPlr) &&
            get_player_world_pos(pid, localPlr, my_pos) &&
            read_camera_vp(pid, matchGame, vp)) {

            uintptr_t local_klass = untag_ptr(read_val<uintptr_t>(pid, localPlr));
            int32_t my_team       = read_val<int32_t>(pid, localPlr + Offsets::PLR_TEAM_INDEX);
            get_players(pid, matchObj, local_klass, raw_players);

            for (uintptr_t p : raw_players) {
                if (p == localPlr) continue;
                if (read_val<uint8_t>(pid, p + Offsets::PLR_IS_DEAD) != 0) continue;

                int32_t tm = read_val<int32_t>(pid, p + Offsets::PLR_TEAM_INDEX);
                if (my_team != 0 && tm == my_team) continue;

                Vec3 feet_3d{};
                if (!get_player_world_pos(pid, p, feet_3d)) continue;

                Vec3 vel = update_velocity(vel_tracks, p, feet_3d, now_sec);
                Vec3 head_3d = { feet_3d.x, feet_3d.y + 1.65f, feet_3d.z };

                Vec2 f2{}, h2{};
                if (!world_to_screen(vp, feet_3d, f2) || !world_to_screen(vp, head_3d, h2)) continue;

                float box_h = f2.y - h2.y;
                if (box_h < 6.0f || box_h > SCREEN_H * 1.4f) continue;
                if (h2.x < -60.0f || h2.x > SCREEN_W + 60.0f) continue;
                if (f2.y < -60.0f || h2.y > SCREEN_H + 60.0f) continue;

                // Tinh diem dau don truoc theo van toc 3D (giam he so truc Y de tranh nhay vo)
                float lead = aim_cfg.lead_sec;
                Vec3 pred_head_3d = {
                    head_3d.x + vel.x * lead,
                    head_3d.y + vel.y * (lead * 0.45f),
                    head_3d.z + vel.z * lead
                };
                Vec2 pred_h2 = h2;
                world_to_screen(vp, pred_head_3d, pred_h2);

                OverlayTarget t{};
                t.ptr    = p;
                t.head_x = h2.x;
                t.head_y = h2.y;
                t.feet_y = f2.y;
                t.box_h  = box_h;
                t.aim_x  = pred_h2.x;
                t.aim_y  = pred_h2.y + box_h * aim_cfg.aim_y;
                t.dist   = vec3_dist(my_pos, feet_3d);
                t.is_bot = read_val<uint8_t>(pid, p + Offsets::PLR_IS_BOT) != 0 ? 1 : 0;
                visible.push_back(t);
            }
        }

        bool want_aim = (aim_cfg.enabled != 0) && virt_touch.is_ready() &&
                        (aim_cfg.always_on != 0 || touch_mon.is_firing());

        int aim_active_flag = 0;
        if (want_aim) {
            const OverlayTarget *chosen = nullptr;

            if (locked_plr != 0) {
                for (const auto &t : visible) {
                    if (t.ptr == locked_plr) {
                        if (std::hypot(t.aim_x - CENTER_X, t.aim_y - CENTER_Y) <= aim_cfg.fov) {
                            chosen = &t;
                        }
                        break;
                    }
                }
                if (!chosen) locked_plr = 0;
            }

            // Chi khoa khi tam sung dang nam TREN THAN dich (Body Gate)
            if (!chosen) {
                float best_body_err = 99999.0f;
                for (const auto &t : visible) {
                    float half_w = std::max(14.0f, t.box_h * 0.32f) + aim_cfg.body_pad;
                    bool on_body = (std::fabs(t.head_x - CENTER_X) <= half_w) &&
                                   (CENTER_Y >= t.head_y - aim_cfg.body_pad) &&
                                   (CENTER_Y <= t.feet_y + aim_cfg.body_pad);
                    if (!on_body) continue;

                    float mid_y = (t.head_y + t.feet_y) * 0.5f;
                    float err = std::hypot(t.head_x - CENTER_X, mid_y - CENTER_Y);
                    if (err < best_body_err) {
                        best_body_err = err;
                        chosen = &t;
                    }
                }
                if (chosen) locked_plr = chosen->ptr;
            }

            if (chosen) {
                aim_active_flag = 1;
                float dx = chosen->aim_x - CENTER_X;
                float dy = chosen->aim_y - CENTER_Y;
                float err = std::hypot(dx, dy);

                // Deadzone tu co theo kich thuoc muc tieu (1.8px o xa .. 4.5px o gan)
                float eff_deadzone = std::clamp(chosen->box_h * 0.04f, 1.8f, 4.5f);
                if (err > eff_deadzone) {
                    float sx = dx * aim_cfg.gain_x;
                    // Keo len dau (dy < 0) dung gain_y manh hon de pha dinh nguc
                    float sy = dy * (dy < 0.0f ? aim_cfg.gain_y : aim_cfg.gain_x);

                    float step_len = std::hypot(sx, sy);
                    float floor_step = std::min(aim_cfg.min_step, err * 0.75f);
                    if (step_len > 0.001f && step_len < floor_step) {
                        float scale = floor_step / step_len;
                        sx *= scale;
                        sy *= scale;
                    }

                    sx = std::clamp(sx, -aim_cfg.max_step, aim_cfg.max_step);
                    sy = std::clamp(sy, -aim_cfg.max_step, aim_cfg.max_step);
                    virt_touch.nudge(sx, sy);
                }
            } else if (virt_touch.is_active()) {
                virt_touch.touch_up();
            }
        } else {
            locked_plr = 0;
            if (virt_touch.is_active()) {
                virt_touch.touch_up();
            }
        }

        // Giu nguyen nhip gui UDP ~30 FPS (moi 4 ticks o 120Hz) de FFOverlay nhe & khong vang
        if (tick % 4 == 0) {
            if (visible.size() > 1) {
                std::sort(visible.begin(), visible.end(),
                          [](const OverlayTarget &a, const OverlayTarget &b) {
                              return a.dist < b.dist;
                          });
            }
            size_t send_n = std::min(visible.size(), MAX_SEND);
            int len = snprintf(packet, sizeof(packet), "F,%.0f,%.0f,%zu,%d\n",
                               SCREEN_W, SCREEN_H, send_n, aim_active_flag);
            for (size_t i = 0; i < send_n; ++i) {
                const auto &t = visible[i];
                if (len >= static_cast<int>(sizeof(packet)) - 64) break;
                len += snprintf(packet + len, sizeof(packet) - static_cast<size_t>(len),
                                "T,%.0f,%.0f,%.0f,%.0f,%d\n",
                                t.head_x, t.head_y, t.feet_y, t.dist, t.is_bot);
            }
            sendto(sock, packet, static_cast<size_t>(len), 0,
                   reinterpret_cast<struct sockaddr *>(&dst), sizeof(dst));
        }

        usleep(8000); // ~120Hz
    }

    cfg_ctrl.stop();
    touch_mon.stop();
    virt_touch.destroy();
    close(sock);
    return 0;
}
