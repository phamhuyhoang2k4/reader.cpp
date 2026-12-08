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
    constexpr uintptr_t PLR_NICKNAME    = 0x498;
    constexpr uintptr_t PLR_IS_BOT      = 0x4A0;

    constexpr uintptr_t UNITY_GO        = 0x30;
    constexpr uintptr_t UNITY_COMP_ARR  = 0x30;
    constexpr uintptr_t UNITY_TF_ACCESS = 0x38;
    constexpr uintptr_t UNITY_HIER_TRS  = 0x18;
}

constexpr float SCREEN_W   = 1520.0f;
constexpr float SCREEN_H   = 720.0f;
constexpr float CENTER_X   = SCREEN_W * 0.5f;
constexpr float CENTER_Y   = SCREEN_H * 0.5f;
constexpr uint16_t UDP_PORT = 27015;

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
    float box_h;
    float dist;
    int is_ally;
    int is_bot;
    std::string nick;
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

// Doc chuoi ten va loc bo dau phay / xuong dong de khong vo dinh dang goi tin
std::string read_il2cpp_string(pid_t pid, uintptr_t str_ptr) {
    if (!is_valid_ptr(str_ptr)) return "";
    int32_t len = read_val<int32_t>(pid, str_ptr + 0x10);
    if (len <= 0 || len > 32) return "";
    std::vector<uint16_t> buf(static_cast<size_t>(len));
    if (!read_mem(pid, str_ptr + 0x14, buf.data(), buf.size() * 2)) return "";
    std::string out;
    out.reserve(buf.size());
    for (uint16_t ch : buf) {
        if (ch >= 32 && ch < 127 && ch != ',' && ch != '\n' && ch != '\r') {
            out.push_back(static_cast<char>(ch));
        } else {
            out.push_back('?');
        }
    }
    return out;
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

std::vector<uintptr_t> get_players(pid_t pid, uintptr_t matchObj, uintptr_t local_klass) {
    std::vector<uintptr_t> players;
    uintptr_t dict = read_val<uintptr_t>(pid, matchObj + Offsets::PLAYER_DICT);
    if (!is_valid_ptr(dict)) return players;

    uintptr_t entries = read_val<uintptr_t>(pid, dict + 0x18);
    int32_t count     = read_val<int32_t>(pid, dict + 0x20);
    if (!is_valid_ptr(entries) || count <= 0 || count > 250) return players;

    int32_t max_len = read_val<int32_t>(pid, entries + 0x18);
    if (max_len > 0 && count > max_len) count = max_len;

    std::vector<DictEntry24> buf(static_cast<size_t>(count));
    if (!read_mem(pid, entries + 0x20, buf.data(), buf.size() * sizeof(DictEntry24))) return players;

    for (const auto &e : buf) {
        if (e.hashCode < 0) continue;
        uintptr_t p = untag_ptr(e.value);
        if (!is_valid_ptr(p)) continue;
        if (untag_ptr(read_val<uintptr_t>(pid, p)) != local_klass) continue;
        players.push_back(p);
    }
    return players;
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

// Che do tu kiem tra goi tin UDP (--listen): nhan 3 khung roi in ra Terminal
int run_udp_listener() {
    int sock = socket(AF_INET, SOCK_DGRAM, 0);
    if (sock < 0) {
        printf("[-] Khong tao duoc UDP socket: %s\n", strerror(errno));
        return 1;
    }

    int reuse = 1;
    setsockopt(sock, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof(reuse));

    struct timeval tv{5, 0};
    setsockopt(sock, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));

    struct sockaddr_in addr{};
    addr.sin_family      = AF_INET;
    addr.sin_port        = htons(UDP_PORT);
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    if (bind(sock, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) < 0) {
        printf("[-] Bind cong %u that bai: %s\n", UDP_PORT, strerror(errno));
        close(sock);
        return 1;
    }

    printf("[*] Dang lang nghe UDP 127.0.0.1:%u (toi da 5 giay)...\n", UDP_PORT);
    char buf[4096];
    for (int i = 1; i <= 3; ++i) {
        ssize_t n = recvfrom(sock, buf, sizeof(buf) - 1, 0, nullptr, nullptr);
        if (n <= 0) {
            printf("[-] Het thoi gian cho (khong nhan duoc goi tin nao). Hay dam bao ff_reader dang chay nen.\n");
            close(sock);
            return 1;
        }
        buf[n] = '\0';
        printf("\n--- GOI TIN #%d (%zd bytes) ---\n%s", i, n, buf);
        usleep(150000);
    }

    printf("\n[+] XAC NHAN MOC 4.1 THANH CONG: Luong UDP 127.0.0.1:%u hoat dong on dinh.\n", UDP_PORT);
    close(sock);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && std::strcmp(argv[1], "--listen") == 0) {
        return run_udp_listener();
    }

    signal(SIGINT, handle_sigint);
    signal(SIGTERM, handle_sigint);

    pid_t pid = find_pid("com.dts.freefireth");
    if (pid <= 0) {
        printf("[-] Khong tim thay tien trinh com.dts.freefireth\n");
        return 1;
    }

    uintptr_t base = find_module_base(pid, "libil2cpp.so");
    uint32_t magic = 0;
    if (base == 0 || !read_mem(pid, base, &magic, sizeof(magic)) || magic != 0x464C457F) {
        printf("[-] Loi doc ELF Magic\n");
        return 1;
    }

    uintptr_t slot    = read_val<uintptr_t>(pid, base + Offsets::GAMEFACADE_GOT);
    uintptr_t cls     = read_val<uintptr_t>(pid, slot);
    uintptr_t statics = read_val<uintptr_t>(pid, cls + Offsets::STATIC_FIELDS);
    if (!is_valid_ptr(statics)) {
        printf("[-] Khong doc duoc GameFacade static_fields\n");
        return 1;
    }

    int sock = socket(AF_INET, SOCK_DGRAM, 0);
    if (sock < 0) {
        printf("[-] Loi tao UDP socket: %s\n", strerror(errno));
        return 1;
    }

    struct sockaddr_in dst{};
    dst.sin_family      = AF_INET;
    dst.sin_port        = htons(UDP_PORT);
    dst.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    printf("[+] FF_READER UDP DAEMON dang chay (PID=%d -> 127.0.0.1:%u | ~50Hz)\n", pid, UDP_PORT);
    fflush(stdout);

    char packet[4096];
    uint64_t frame_id = 0;

    while (g_running) {
        if (kill(pid, 0) != 0) {
            printf("\n[-] Tien trinh game da dong.\n");
            break;
        }

        uintptr_t matchGame = read_val<uintptr_t>(pid, statics + Offsets::CUR_MATCH_GAME);
        uintptr_t matchObj  = is_valid_ptr(matchGame) ? read_val<uintptr_t>(pid, matchGame + Offsets::M_MATCH) : 0;
        uintptr_t localPlr  = is_valid_ptr(matchObj)  ? untag_ptr(read_val<uintptr_t>(pid, matchObj + Offsets::LOCAL_PLAYER)) : 0;

        Vec3 my_pos{};
        float vp[16]{};
        std::vector<OverlayTarget> visible;
        int32_t my_team = 0;

        if (is_valid_ptr(localPlr) &&
            get_player_world_pos(pid, localPlr, my_pos) &&
            read_camera_vp(pid, matchGame, vp)) {

            uintptr_t local_klass = untag_ptr(read_val<uintptr_t>(pid, localPlr));
            my_team               = read_val<int32_t>(pid, localPlr + Offsets::PLR_TEAM_INDEX);
            auto raw_players      = get_players(pid, matchObj, local_klass);

            for (uintptr_t p : raw_players) {
                if (p == localPlr) continue;
                if (read_val<uint8_t>(pid, p + Offsets::PLR_IS_DEAD) != 0) continue;

                Vec3 feet_3d{};
                if (!get_player_world_pos(pid, p, feet_3d)) continue;
                Vec3 head_3d = { feet_3d.x, feet_3d.y + 1.65f, feet_3d.z };

                Vec2 f2{}, h2{};
                if (!world_to_screen(vp, feet_3d, f2) || !world_to_screen(vp, head_3d, h2)) continue;

                float box_h = f2.y - h2.y;
                // Ha nguong xuong 0.5px de giu lai toan bo muc tieu tam xa co trong RAM
                if (box_h < 0.5f || box_h > SCREEN_H * 1.6f) continue;
                if (h2.x < -120.0f || h2.x > SCREEN_W + 120.0f) continue;
                if (f2.y < -120.0f || h2.y > SCREEN_H + 120.0f) continue;

                OverlayTarget t{};
                t.head_x  = h2.x;
                t.head_y  = h2.y;
                t.feet_y  = f2.y;
                t.box_h   = box_h;
                t.dist    = vec3_dist(my_pos, feet_3d);
                int32_t tm = read_val<int32_t>(pid, p + Offsets::PLR_TEAM_INDEX);
                t.is_ally = (my_team != 0 && tm == my_team) ? 1 : 0;
                t.is_bot  = read_val<uint8_t>(pid, p + Offsets::PLR_IS_BOT) != 0 ? 1 : 0;
                t.nick    = read_il2cpp_string(pid, read_val<uintptr_t>(pid, p + Offsets::PLR_NICKNAME));
                visible.push_back(std::move(t));
            }

            // Sap xep gan -> xa de uu tien goi tin va ve muc tieu gan de len tren
            std::sort(visible.begin(), visible.end(),
                      [](const OverlayTarget &a, const OverlayTarget &b) {
                          return a.dist < b.dist;
                      });
        }
            }
        }

        // Dinh dang goi tin:
        // Dong 1: F,<w>,<h>,<so_muc_tieu>,<frame_id>
        // Cac dong sau: T,<head_x>,<head_y>,<feet_y>,<box_h>,<dist>,<ally>,<bot>,<nick>
        int len = snprintf(packet, sizeof(packet), "F,%.0f,%.0f,%zu,%llu\n",
                           SCREEN_W, SCREEN_H, visible.size(),
                           static_cast<unsigned long long>(++frame_id));

        for (const auto &t : visible) {
            if (len >= static_cast<int>(sizeof(packet)) - 128) break;
            len += snprintf(packet + len, sizeof(packet) - static_cast<size_t>(len),
                            "T,%.1f,%.1f,%.1f,%.1f,%.1f,%d,%d,%s\n",
                            t.head_x, t.head_y, t.feet_y, t.box_h, t.dist,
                            t.is_ally, t.is_bot, t.nick.c_str());
        }

        sendto(sock, packet, static_cast<size_t>(len), 0,
               reinterpret_cast<struct sockaddr *>(&dst), sizeof(dst));

        if (frame_id % 50 == 0) {
            printf("\r[+] Da phat %llu khung | Muc tieu trong MH: %2zu | Kich thuoc goi: %4d bytes   ",
                   static_cast<unsigned long long>(frame_id), visible.size(), len);
            fflush(stdout);
        }

        usleep(20000); // 20ms (~50 FPS)
    }

    close(sock);
    printf("\n[+] Da dung FF_READER UDP daemon.\n");
    return 0;
}
