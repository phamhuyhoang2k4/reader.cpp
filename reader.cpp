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
#include <dirent.h>
#include <fcntl.h>
#include <fstream>
#include <linux/input.h>
#include <linux/uinput.h>
#include <netinet/in.h>
#include <string>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/uio.h>
#include <thread>
#include <unistd.h>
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

constexpr float SCREEN_W    = 1520.0f;
constexpr float SCREEN_H    = 720.0f;
constexpr float CENTER_X    = SCREEN_W * 0.5f;
constexpr float CENTER_Y    = SCREEN_H * 0.5f;
constexpr uint16_t UDP_PORT = 27015;
constexpr size_t MAX_SEND   = 12;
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

struct OverlayTarget {
    float head_x;
    float head_y;
    float feet_y;
    float dist;
    int is_bot;
};

struct AimConfig {
    int enabled      = 1;     // 1 = bat ghim tam, 0 = chi chay ESP
    float fov        = 160.0f;// Ban kinh vong FOV quanh tam (px)
    float gain       = 0.28f; // He so keo moi khung (nho = muot, lon = nhanh)
    float max_step   = 28.0f; // Buoc vuot toi da moi khung (px)
    float deadzone   = 6.0f;  // Vung chet quanh tam de chong rung (px)
    float aim_y      = 0.08f; // 0.0 = dinh dau, 0.15 = co/nguc tren, 0.4 = giua than
    float fire_x     = 1300.0f;
    float fire_y     = 520.0f;
    float fire_r     = 170.0f;
    int always_on    = 0;     // 1 = tu keo khong can giu nut ban (chi dung de test)
};

static volatile sig_atomic_t g_running = 1;
static void handle_sigint(int) { g_running = 0; }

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

// ============================================================================
// HE THONG CAM UNG AO (/dev/uinput) & DOC NUT BAN (/dev/input/event2)
// ============================================================================
class UInputTouch {
    int fd_ = -1;
    int tracking_id_ = 100;
    bool active_ = false;
    float cur_x_ = 900.0f;
    float cur_y_ = 360.0f;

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

    // Dich chuyen tuong doi theo (step_x, step_y), tu dong nha & dat lai neu gan mep man hinh
    void nudge(float step_x, float step_y) {
        if (fd_ < 0) return;
        if (!active_) {
            touch_down(900, 360);
        }
        float nx = cur_x_ + step_x;
        float ny = cur_y_ + step_y;
        if (nx < 250.0f || nx > 1270.0f || ny < 120.0f || ny > 600.0f) {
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
        int raw_x = 0;
        int raw_y = 0;
    };

    int fd_ = -1;
    std::atomic<bool> firing_{false};
    std::atomic<float> fire_x_{1300.0f};
    std::atomic<float> fire_y_{520.0f};
    std::atomic<float> fire_r_{170.0f};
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
                    usleep(4000);
                    continue;
                }
                break;
            }

            if (ev.type == EV_ABS) {
                if (ev.code == ABS_MT_SLOT) {
                    if (ev.value >= 0 && ev.value < 10) cur_slot = ev.value;
                } else if (ev.code == ABS_MT_TRACKING_ID) {
                    slots[cur_slot].down = (ev.value >= 0);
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
                    // Quy doi nguoc raw (720x1520) -> ngang (1520x720) cho SurfaceOrientation = 1
                    float lx = static_cast<float>(slots[i].raw_y);
                    float ly = static_cast<float>(719 - slots[i].raw_x);
                    float dx = lx - fx;
                    float dy = ly - fy;
                    if (dx * dx + dy * dy <= fr2) {
                        hit = true;
                        break;
                    }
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
        if (started_ && th_.joinable()) {
            th_.join();
        }
        started_ = false;
    }

    ~TouchMonitor() { stop(); }
};

void load_aim_config(AimConfig &cfg, time_t &last_mtime) {
    struct stat st{};
    if (stat(AIM_CFG_PATH, &st) != 0) {
        // Tu tao file cau hinh mac dinh neu chua co
        if (last_mtime == 0) {
            std::ofstream out(AIM_CFG_PATH);
            if (out) {
                out << "enabled=1\n"
                    << "fov=160\n"
                    << "gain=0.28\n"
                    << "max_step=28\n"
                    << "deadzone=6\n"
                    << "aim_y=0.08\n"
                    << "fire_x=1300\n"
                    << "fire_y=520\n"
                    << "fire_r=170\n"
                    << "always_on=0\n";
            }
            last_mtime = 1;
        }
        return;
    }
    if (st.st_mtime == last_mtime) return;
    last_mtime = st.st_mtime;

    std::ifstream in(AIM_CFG_PATH);
    std::string line;
    while (std::getline(in, line)) {
        auto eq = line.find('=');
        if (eq == std::string::npos) continue;
        std::string k = line.substr(0, eq);
        float v = std::strtof(line.substr(eq + 1).c_str(), nullptr);
        if (k == "enabled")        cfg.enabled   = static_cast<int>(v);
        else if (k == "fov")       cfg.fov       = v;
        else if (k == "gain")      cfg.gain      = v;
        else if (k == "max_step")  cfg.max_step  = v;
        else if (k == "deadzone")  cfg.deadzone  = v;
        else if (k == "aim_y")     cfg.aim_y     = v;
        else if (k == "fire_x")    cfg.fire_x    = v;
        else if (k == "fire_y")    cfg.fire_y    = v;
        else if (k == "fire_r")    cfg.fire_r    = v;
        else if (k == "always_on") cfg.always_on = static_cast<int>(v);
    }
}

int run_find_fire() {
    int fd = open(TOUCH_DEV, O_RDONLY);
    if (fd < 0) {
        printf("[-] Khong mo duoc %s: %s\n", TOUCH_DEV, strerror(errno));
        return 1;
    }
    printf("[+] Hay CHAM vao nut ban trong game (Ctrl+C de thoat)...\n");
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
            int lx = raw_y;
            int ly = 719 - raw_x;
            printf("  Toa do ngang (1520x720): fire_x=%d | fire_y=%d\n", lx, ly);
            fflush(stdout);
        }
    }
    close(fd);
    return 0;
}

int run_uinput_test() {
    UInputTouch touch;
    if (!touch.init()) {
        printf("[-] Loi khoi tao /dev/uinput\n");
        return 1;
    }
    printf("[+] Cho 2 giay -> vuot camera sang PHAI (+250px)...\n");
    fflush(stdout);
    sleep(2);

    int start_x = 1000, start_y = 360;
    touch.touch_down(start_x, start_y);
    for (int i = 1; i <= 25; ++i) {
        touch.touch_move(start_x + i * 10, start_y);
        usleep(16000);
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
    addr.sin_port        = htons(UDP_PORT);
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (bind(sock, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) < 0) {
        close(sock);
        return 1;
    }

    printf("[*] Dang lang nghe UDP 127.0.0.1:%u...\n", UDP_PORT);
    char buf[2048];
    for (int i = 1; i <= 3; ++i) {
        ssize_t n = recvfrom(sock, buf, sizeof(buf) - 1, 0, nullptr, nullptr);
        if (n <= 0) {
            printf("[-] Khong nhan duoc goi tin.\n");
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
    dst.sin_port        = htons(UDP_PORT);
    dst.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    AimConfig aim_cfg{};
    time_t cfg_mtime = 0;
    load_aim_config(aim_cfg, cfg_mtime);

    UInputTouch virt_touch;
    virt_touch.init();

    TouchMonitor touch_mon;
    touch_mon.update_zone(aim_cfg.fire_x, aim_cfg.fire_y, aim_cfg.fire_r);
    touch_mon.start(TOUCH_DEV);

    char packet[1024];
    std::vector<uintptr_t> raw_players;
    std::vector<OverlayTarget> visible;
    raw_players.reserve(64);
    visible.reserve(32);

    uint64_t tick = 0;

    while (g_running) {
        if (kill(pid, 0) != 0) break;
        ++tick;

        // Nap lai ff_aim.cfg moi ~1 giay (60 ticks)
        if (tick % 60 == 0) {
            load_aim_config(aim_cfg, cfg_mtime);
            touch_mon.update_zone(aim_cfg.fire_x, aim_cfg.fire_y, aim_cfg.fire_r);
        }

        uintptr_t matchGame = read_val<uintptr_t>(pid, statics + Offsets::CUR_MATCH_GAME);
        uintptr_t matchObj  = is_valid_ptr(matchGame) ? read_val<uintptr_t>(pid, matchGame + Offsets::M_MATCH) : 0;
        uintptr_t localPlr  = is_valid_ptr(matchObj)  ? untag_ptr(read_val<uintptr_t>(pid, matchObj + Offsets::LOCAL_PLAYER)) : 0;

        visible.clear();
        Vec3 my_pos{};
        float vp[16]{};

        bool has_aim_target = false;
        float best_fov = aim_cfg.fov;
        float aim_dx = 0.0f, aim_dy = 0.0f;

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
                Vec3 head_3d = { feet_3d.x, feet_3d.y + 1.65f, feet_3d.z };

                Vec2 f2{}, h2{};
                if (!world_to_screen(vp, feet_3d, f2) || !world_to_screen(vp, head_3d, h2)) continue;

                float box_h = f2.y - h2.y;
                if (box_h < 6.0f || box_h > SCREEN_H * 1.4f) continue;
                if (h2.x < -60.0f || h2.x > SCREEN_W + 60.0f) continue;
                if (f2.y < -60.0f || h2.y > SCREEN_H + 60.0f) continue;

                OverlayTarget t{};
                t.head_x = h2.x;
                t.head_y = h2.y;
                t.feet_y = f2.y;
                t.dist   = vec3_dist(my_pos, feet_3d);
                t.is_bot = read_val<uint8_t>(pid, p + Offsets::PLR_IS_BOT) != 0 ? 1 : 0;
                visible.push_back(t);

                // Chon muc tieu gan tam ngam nhat trong vong FOV
                float target_y = h2.y + box_h * aim_cfg.aim_y;
                float dx = h2.x - CENTER_X;
                float dy = target_y - CENTER_Y;
                float fov_d = std::hypot(dx, dy);
                if (fov_d < best_fov) {
                    best_fov = fov_d;
                    aim_dx = dx;
                    aim_dy = dy;
                    has_aim_target = true;
                }
            }
        }

        // Xu ly keo tam muot o 60Hz khi dang giu nut ban
        bool want_aim = (aim_cfg.enabled != 0) && virt_touch.is_ready() &&
                        (aim_cfg.always_on != 0 || touch_mon.is_firing());

        if (want_aim && has_aim_target) {
            float err = std::hypot(aim_dx, aim_dy);
            if (err > aim_cfg.deadzone) {
                float sx = std::clamp(aim_dx * aim_cfg.gain, -aim_cfg.max_step, aim_cfg.max_step);
                float sy = std::clamp(aim_dy * aim_cfg.gain, -aim_cfg.max_step, aim_cfg.max_step);
                virt_touch.nudge(sx, sy);
            }
        } else if (virt_touch.is_active()) {
            virt_touch.touch_up();
        }

        // Gui UDP cho FFOverlay moi 2 ticks (~30 FPS) de giu app nhe & khong vang
        if (tick % 2 == 0) {
            if (visible.size() > 1) {
                std::sort(visible.begin(), visible.end(),
                          [](const OverlayTarget &a, const OverlayTarget &b) {
                              return a.dist < b.dist;
                          });
            }
            size_t send_n = std::min(visible.size(), MAX_SEND);
            int len = snprintf(packet, sizeof(packet), "F,%.0f,%.0f,%zu\n", SCREEN_W, SCREEN_H, send_n);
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

        usleep(16000); // ~60Hz
    }

    touch_mon.stop();
    virt_touch.destroy();
    close(sock);
    return 0;
}
