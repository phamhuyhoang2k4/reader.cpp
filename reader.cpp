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
    constexpr uintptr_t GAMEFACADE_GOT_TH = 0xA72E4E0; // com.dts.freefireth
    constexpr uintptr_t GAMEFACADE_GOT_VN = 0xA72E8A0; // com.garena.ffvn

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
    constexpr uintptr_t PLR_HEAD_NODE   = 0x6A0; // ITransformNode (GBKFHDFCPMD)
    constexpr uintptr_t TFNODE_TF       = 0x10;  // TransformNode.<transform>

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
constexpr size_t MAX_SEND   = 8;
constexpr float MAX_DIST    = 150.0f;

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

struct GameTarget {
    const char *pkg;
    uintptr_t gamefacade_got;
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

void protect_oom(pid_t target_pid, const char *score = "-700") {
    if (target_pid <= 0) return;
    char path[64];
    snprintf(path, sizeof(path), "/proc/%d/oom_score_adj", target_pid);
    FILE *f = fopen(path, "w");
    if (f) {
        fputs(score, f);
        fclose(f);
    }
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

bool get_native_transform_pos(pid_t pid, uintptr_t tf, Vec3 &out) {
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

bool get_component_world_pos(pid_t pid, uintptr_t comp_ptr, Vec3 &out) {
    uintptr_t cached = untag_ptr(read_val<uintptr_t>(pid, comp_ptr + Offsets::PLR_CACHED_PTR));
    if (!is_valid_ptr(cached)) return false;

    uintptr_t go  = untag_ptr(read_val<uintptr_t>(pid, cached + Offsets::UNITY_GO));
    uintptr_t arr = untag_ptr(read_val<uintptr_t>(pid, go + Offsets::UNITY_COMP_ARR));
    uintptr_t tf  = untag_ptr(read_val<uintptr_t>(pid, arr + 0x08));
    return get_native_transform_pos(pid, tf, out);
}

bool get_player_head_pos(pid_t pid, uintptr_t plr_ptr, const Vec3 &feet, Vec3 &out) {
    uintptr_t node = untag_ptr(read_val<uintptr_t>(pid, plr_ptr + Offsets::PLR_HEAD_NODE));
    if (is_valid_ptr(node)) {
        uintptr_t tf_cs = untag_ptr(read_val<uintptr_t>(pid, node + Offsets::TFNODE_TF));
        if (is_valid_ptr(tf_cs)) {
            uintptr_t tf_nat = untag_ptr(read_val<uintptr_t>(pid, tf_cs + Offsets::PLR_CACHED_PTR));
            Vec3 h{};
            if (get_native_transform_pos(pid, tf_nat, h)) {
                float dx = h.x - feet.x;
                float dy = h.y - feet.y;
                float dz = h.z - feet.z;
                if (dy >= 0.05f && dy <= 2.30f && (dx * dx + dz * dz) <= 6.25f) {
                    out = h;
                    return true;
                }
            }
        }
    }
    out = { feet.x, feet.y + 1.65f, feet.z };
    return false;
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

bool read_camera_vp(pid_t pid, uintptr_t matchGame, float vp[16], uintptr_t *out_cam_cs = nullptr) {
    uintptr_t cam_mgr = untag_ptr(read_val<uintptr_t>(pid, matchGame + Offsets::CAM_MGR));
    if (!is_valid_ptr(cam_mgr)) return false;
    uintptr_t cam_cs  = untag_ptr(read_val<uintptr_t>(pid, cam_mgr + Offsets::CAM_MGR_MAIN));
    if (!is_valid_ptr(cam_cs)) return false;
    if (out_cam_cs) *out_cam_cs = cam_cs;
    uintptr_t cam_nat = untag_ptr(read_val<uintptr_t>(pid, cam_cs + Offsets::CAM_NATIVE_PTR));
    if (!is_valid_ptr(cam_nat)) return false;
    return read_mem(pid, cam_nat + Offsets::CAM_VP_MATRIX, vp, sizeof(float) * 16);
}

bool world_to_screen(const float m[16], const Vec3 &p, Vec2 &out, float *out_w = nullptr) {
    float x = p.x * m[0] + p.y * m[4] + p.z * m[8]  + m[12];
    float y = p.x * m[1] + p.y * m[5] + p.z * m[9]  + m[13];
    float w = p.x * m[3] + p.y * m[7] + p.z * m[11] + m[15];
    if (!std::isfinite(x) || !std::isfinite(y) || !std::isfinite(w) || w <= 0.35f) return false;

    if (out_w) *out_w = w;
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

    printf("[*] Dang lang nghe UDP 127.0.0.1:%u (HeadNode, FF VN + FF TH)...\n", UDP_PORT);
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
    if (argc > 1 && std::strcmp(argv[1], "--listen") == 0) {
        return run_udp_listener();
    }

    signal(SIGINT, handle_sigint);
    signal(SIGTERM, handle_sigint);

    const GameTarget targets[] = {
        { "com.garena.ffvn",    Offsets::GAMEFACADE_GOT_VN },
        { "com.dts.freefireth", Offsets::GAMEFACADE_GOT_TH },
    };

    pid_t pid = -1;
    const char *active_pkg = nullptr;
    uintptr_t gamefacade_got = 0;
    for (const auto &gt : targets) {
        pid = find_pid(gt.pkg);
        if (pid > 0) {
            active_pkg = gt.pkg;
            gamefacade_got = gt.gamefacade_got;
            break;
        }
    }
    if (pid <= 0) return 1;

    protect_oom(getpid());

    uintptr_t base = find_module_base(pid, "libil2cpp.so");
    uint32_t magic = 0;
    if (base == 0 || !read_mem(pid, base, &magic, sizeof(magic)) || magic != 0x464C457F) return 1;

    uintptr_t slot    = read_val<uintptr_t>(pid, base + gamefacade_got);
    uintptr_t cls     = read_val<uintptr_t>(pid, slot);
    uintptr_t statics = is_valid_ptr(cls) ? read_val<uintptr_t>(pid, cls + Offsets::STATIC_FIELDS) : 0;
    if (!is_valid_ptr(statics) && is_valid_ptr(slot)) {
        statics = read_val<uintptr_t>(pid, slot + Offsets::STATIC_FIELDS);
    }
    if (!is_valid_ptr(statics)) return 1;

    printf("[*] Attached: %s (PID=%d, base=0x%lx, GOT=0x%lx, HeadNode=0x%lx)\n",
           active_pkg, pid, static_cast<unsigned long>(base),
           static_cast<unsigned long>(gamefacade_got),
           static_cast<unsigned long>(Offsets::PLR_HEAD_NODE));
    fflush(stdout);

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

    pid_t ov_pid = -1;
    uint32_t tick = 0;

    uintptr_t cached_match = 0;
    uintptr_t cached_klass = 0;
    int32_t cached_team    = 0;

    while (g_running) {
        if (kill(pid, 0) != 0) break;

        if ((tick++ % 60) == 0) {
            if (ov_pid <= 0 || kill(ov_pid, 0) != 0) {
                ov_pid = find_pid("com.ff.overlay");
            }
            protect_oom(ov_pid);
        }

        uintptr_t matchGame = read_val<uintptr_t>(pid, statics + Offsets::CUR_MATCH_GAME);
        uintptr_t matchObj  = is_valid_ptr(matchGame) ? read_val<uintptr_t>(pid, matchGame + Offsets::M_MATCH) : 0;
        uintptr_t localPlr  = is_valid_ptr(matchObj)  ? untag_ptr(read_val<uintptr_t>(pid, matchObj + Offsets::LOCAL_PLAYER)) : 0;

        if (matchObj != cached_match) {
            cached_match = matchObj;
            cached_klass = 0;
            cached_team  = 0;
        }

        if (is_valid_ptr(localPlr)) {
            uintptr_t k = untag_ptr(read_val<uintptr_t>(pid, localPlr));
            if (is_valid_ptr(k)) cached_klass = k;

            int32_t cur_team = read_val<int32_t>(pid, localPlr + Offsets::PLR_TEAM_INDEX);
            if (cur_team != 0) cached_team = cur_team;
        }

        visible.clear();
        float vp[16]{};
        uintptr_t cam_cs = 0;

        if (is_valid_ptr(matchObj) &&
            is_valid_ptr(cached_klass) &&
            read_camera_vp(pid, matchGame, vp, &cam_cs)) {

            bool local_alive = is_valid_ptr(localPlr) &&
                               read_val<uint8_t>(pid, localPlr + Offsets::PLR_IS_DEAD) == 0;

            Vec3 ref_pos{};
            bool has_ref_pos = false;
            if (local_alive) {
                has_ref_pos = get_component_world_pos(pid, localPlr, ref_pos);
            }
            if (!has_ref_pos && is_valid_ptr(cam_cs)) {
                has_ref_pos = get_component_world_pos(pid, cam_cs, ref_pos);
            }

            get_players(pid, matchObj, cached_klass, raw_players);

            for (uintptr_t p : raw_players) {
                if (p == localPlr) continue;
                if (read_val<uint8_t>(pid, p + Offsets::PLR_IS_DEAD) != 0) continue;

                int32_t tm = read_val<int32_t>(pid, p + Offsets::PLR_TEAM_INDEX);
                if (cached_team != 0 && tm == cached_team) continue;

                Vec3 feet_3d{};
                if (!get_component_world_pos(pid, p, feet_3d)) continue;

                float dist = 0.0f;
                if (has_ref_pos) {
                    dist = vec3_dist(ref_pos, feet_3d);
                    if (dist > MAX_DIST) continue;
                }

                Vec3 head_3d{};
                get_player_head_pos(pid, p, feet_3d, head_3d);

                Vec2 f2{}, h2{};
                float w_depth = 0.0f;
                if (!world_to_screen(vp, feet_3d, f2, &w_depth) || !world_to_screen(vp, head_3d, h2)) continue;

                if (!has_ref_pos) {
                    dist = w_depth;
                    if (dist > MAX_DIST) continue;
                }

                float box_h = f2.y - h2.y;
                if (box_h < 6.0f || box_h > SCREEN_H * 1.4f) continue;
                if (h2.x < -60.0f || h2.x > SCREEN_W + 60.0f) continue;
                if (f2.y < -60.0f || h2.y > SCREEN_H + 60.0f) continue;

                OverlayTarget t{};
                t.head_x = h2.x;
                t.head_y = h2.y;
                t.feet_y = f2.y;
                t.dist   = dist;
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

        usleep(33000);
    }

    close(sock);
    return 0;
}
