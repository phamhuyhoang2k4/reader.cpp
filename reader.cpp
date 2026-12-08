#include <fcntl.h>
#include <linux/input.h>
#include <linux/uinput.h>
#include <algorithm>
#include <arpa/inet.h>
#include <cerrno>
#include <cmath>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <fstream>
#include <netinet/in.h>
#include <string>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/uio.h>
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

struct Vec2 {
    float x, y;
};

struct Vec3 {
    float x, y, z;
};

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

class UInputTouch {
    int fd_ = -1;
    int tracking_id_ = 100;
    bool active_ = false;

    void emit(uint16_t type, uint16_t code, int32_t val) {
        struct input_event ev{};
        ev.type  = type;
        ev.code  = code;
        ev.value = val;
        (void)write(fd_, &ev, sizeof(ev));
    }

    // Quy doi toa do ngang (1520x720) -> truc tho (720x1520) cho SurfaceOrientation = 1
    static void landscape_to_raw(int lx, int ly, int &rx, int &ry) {
        if (lx < 0) lx = 0; else if (lx > 1519) lx = 1519;
        if (ly < 0) ly = 0; else if (ly > 719)  ly = 719;
        rx = 719 - ly;
        ry = lx;
    }

public:
    bool init() {
        fd_ = open("/dev/uinput", O_WRONLY | O_NONBLOCK);
        if (fd_ < 0) {
            printf("[-] Khong mo duoc /dev/uinput: %s\n", strerror(errno));
            return false;
        }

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

        if (write(fd_, &uidev, sizeof(uidev)) != static_cast<ssize_t>(sizeof(uidev))) {
            printf("[-] Loi ghi uinput_user_dev\n");
            close(fd_);
            fd_ = -1;
            return false;
        }
        if (ioctl(fd_, UI_DEV_CREATE) < 0) {
            printf("[-] Loi UI_DEV_CREATE: %s\n", strerror(errno));
            close(fd_);
            fd_ = -1;
            return false;
        }
        usleep(300000); // Cho Android InputReader dang ky thiet bi ao
        return true;
    }

    void touch_down(int lx, int ly) {
        if (fd_ < 0) return;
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
        int rx, ry;
        landscape_to_raw(lx, ly, rx, ry);
        emit(EV_ABS, ABS_MT_SLOT, 0);
        emit(EV_ABS, ABS_MT_POSITION_X, rx);
        emit(EV_ABS, ABS_MT_POSITION_Y, ry);
        emit(EV_SYN, SYN_REPORT, 0);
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

int run_uinput_test() {
    UInputTouch touch;
    if (!touch.init()) return 1;

    printf("[+] Da tao thiet bi cam ung ao 'ff_virt_touch'.\n");
    printf("[*] Cho 2 giay -> se vuot camera sang PHAI (+250px) trong 0.4 giay...\n");
    fflush(stdout);
    sleep(2);

    // Bat dau cham o vung phai man hinh ngang (1000, 360) va vuot sang phai (1250, 360)
    int start_x = 1000, start_y = 360;
    touch.touch_down(start_x, start_y);
    for (int i = 1; i <= 25; ++i) {
        touch.touch_move(start_x + i * 10, start_y);
        usleep(16000); // ~60Hz
    }
    touch.touch_up();

    printf("[+] Da vuot xong! Cho 1 giay roi huy thiet bi ao.\n");
    sleep(1);
    touch.destroy();
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && std::strcmp(argv[1], "--listen") == 0) {
        return run_udp_listener();
    }
    if (argc > 1 && std::strcmp(argv[1], "--test-swipe") == 0) {
        return run_uinput_test();
    }
    signal(SIGINT, handle_sigint);
    signal(SIGTERM, handle_sigint);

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

    char packet[1024];
    std::vector<uintptr_t> raw_players;
    std::vector<OverlayTarget> visible;
    raw_players.reserve(64);
    visible.reserve(32);

    while (g_running) {
        if (kill(pid, 0) != 0) break;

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

                // Bo qua dong doi ngay tu dau (khong doc Transform, khong gui qua UDP)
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
            }

            if (visible.size() > 1) {
                std::sort(visible.begin(), visible.end(),
                          [](const OverlayTarget &a, const OverlayTarget &b) {
                              return a.dist < b.dist;
                          });
            }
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

        usleep(33000); // ~30 FPS, giam ~40% tai CPU so voi 50 FPS
    }

    close(sock);
    return 0;
}
