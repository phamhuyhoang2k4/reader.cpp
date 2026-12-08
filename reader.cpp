#include <algorithm>
#include <cerrno>
#include <cmath>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <fstream>
#include <string>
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
    constexpr uintptr_t CAM_VP_MATRIX   = 0x100; // Du phong: 0x30C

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

constexpr float SCREEN_W = 1520.0f;
constexpr float SCREEN_H = 720.0f;
constexpr float CENTER_X = SCREEN_W * 0.5f;
constexpr float CENTER_Y = SCREEN_H * 0.5f;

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

struct Target2D {
    std::string nick;
    int32_t team;
    bool is_bot;
    float dist;
    bool in_front;
    bool on_screen;
    Vec2 feet_2d;
    Vec2 head_2d;
    float box_h;
    float dx;
    float dy;
    float fov_px;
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

std::string read_il2cpp_string(pid_t pid, uintptr_t str_ptr) {
    if (!is_valid_ptr(str_ptr)) return "";
    int32_t len = read_val<int32_t>(pid, str_ptr + 0x10);
    if (len <= 0 || len > 64) return "";
    std::vector<uint16_t> buf(static_cast<size_t>(len));
    if (!read_mem(pid, str_ptr + 0x14, buf.data(), buf.size() * 2)) return "";
    std::string out;
    out.reserve(buf.size());
    for (uint16_t ch : buf) {
        out.push_back((ch >= 32 && ch < 127) ? static_cast<char>(ch) : '?');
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

// Doc ma tran View-Projection 4x4 (ColMajor, Y-Chuan) tu Cam1 + 0x100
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
    if (!std::isfinite(x) || !std::isfinite(y) || !std::isfinite(w) || w <= 0.1f) return false;

    out.x = CENTER_X * (1.0f + x / w);
    out.y = CENTER_Y * (1.0f - y / w);
    return std::isfinite(out.x) && std::isfinite(out.y);
}

int main() {
    signal(SIGINT, handle_sigint);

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

    while (g_running) {
        if (kill(pid, 0) != 0) {
            printf("\n[-] Tien trinh game da dong.\n");
            break;
        }

        printf("\033[2J\033[H");
        printf("=== FF_READER LIVE 2D W2S (%.0fx%.0f | Tam: %.0f,%.0f | Ctrl+C de dung) ===\n",
               SCREEN_W, SCREEN_H, CENTER_X, CENTER_Y);

        uintptr_t matchGame = read_val<uintptr_t>(pid, statics + Offsets::CUR_MATCH_GAME);
        uintptr_t matchObj  = is_valid_ptr(matchGame) ? read_val<uintptr_t>(pid, matchGame + Offsets::M_MATCH) : 0;
        uintptr_t localPlr  = is_valid_ptr(matchObj)  ? untag_ptr(read_val<uintptr_t>(pid, matchObj + Offsets::LOCAL_PLAYER)) : 0;

        if (!is_valid_ptr(localPlr)) {
            printf("[*] Dang cho vao tran / Khu Huan Luyen...\n");
            fflush(stdout);
            usleep(400000);
            continue;
        }

        Vec3 my_pos{};
        float vp[16]{};
        if (!get_player_world_pos(pid, localPlr, my_pos) || !read_camera_vp(pid, matchGame, vp)) {
            printf("[*] Dang doi khoi tao Transform & Camera...\n");
            fflush(stdout);
            usleep(200000);
            continue;
        }

        uintptr_t local_klass = untag_ptr(read_val<uintptr_t>(pid, localPlr));
        int32_t my_team       = read_val<int32_t>(pid, localPlr + Offsets::PLR_TEAM_INDEX);
        auto raw_players      = get_players(pid, matchObj, local_klass);

        std::vector<Target2D> targets;
        targets.reserve(raw_players.size());

        for (uintptr_t p : raw_players) {
            if (p == localPlr) continue;
            if (read_val<uint8_t>(pid, p + Offsets::PLR_IS_DEAD) != 0) continue;

            Vec3 feet_3d{};
            if (!get_player_world_pos(pid, p, feet_3d)) continue;
            Vec3 head_3d = { feet_3d.x, feet_3d.y + 1.65f, feet_3d.z };

            Target2D t{};
            t.nick   = read_il2cpp_string(pid, read_val<uintptr_t>(pid, p + Offsets::PLR_NICKNAME));
            t.team   = read_val<int32_t>(pid, p + Offsets::PLR_TEAM_INDEX);
            t.is_bot = read_val<uint8_t>(pid, p + Offsets::PLR_IS_BOT) != 0;
            t.dist   = vec3_dist(my_pos, feet_3d);

            Vec2 f2{}, h2{};
            bool ok_f = world_to_screen(vp, feet_3d, f2);
            bool ok_h = world_to_screen(vp, head_3d, h2);
            t.in_front = ok_f && ok_h;

            if (t.in_front) {
                t.feet_2d   = f2;
                t.head_2d   = h2;
                t.box_h     = f2.y - h2.y;
                t.dx        = h2.x - CENTER_X;
                t.dy        = h2.y - CENTER_Y;
                t.fov_px    = std::hypot(t.dx, t.dy);
                t.on_screen = (h2.x >= -60.0f && h2.x <= SCREEN_W + 60.0f &&
                               h2.y >= -60.0f && f2.y <= SCREEN_H + 60.0f);
            } else {
                t.fov_px = 99999.0f;
            }
            targets.push_back(std::move(t));
        }

        // Uu tien hien muc tieu trong man hinh (gan tam ngam nhat) len dau
        std::sort(targets.begin(), targets.end(), [](const Target2D &a, const Target2D &b) {
            if (a.on_screen != b.on_screen) return a.on_screen > b.on_screen;
            if (a.on_screen) return a.fov_px < b.fov_px;
            return a.dist < b.dist;
        });

        printf("-------------------------------------------------------------------------------------\n");
        printf(" STT | TT       | TEN              | K/C    | HEAD (X, Y)   | BOX_H | LECH TAM (dx,dy)\n");
        printf("-------------------------------------------------------------------------------------\n");

        int visible_cnt = 0;
        for (size_t i = 0; i < targets.size(); ++i) {
            const auto &t = targets[i];
            if (t.on_screen) {
                ++visible_cnt;
                const char *mark = (t.fov_px < 45.0f) ? ">>TRUNG<<" : "TRONG_MH ";
                printf(" %3zu | %-8s | %-16s | %5.1fm | (%4.0f, %4.0f)  | %4.0fpx | (%+5.0f, %+5.0f)\n",
                       i + 1, mark, t.nick.c_str(), t.dist,
                       t.head_2d.x, t.head_2d.y, t.box_h, t.dx, t.dy);
            } else if (t.in_front) {
                const char *side = (t.head_2d.x < 0.0f) ? "NGOAI_TR " : "NGOAI_PH ";
                printf(" %3zu | %-8s | %-16s | %5.1fm | (%5.0f, %4.0f) | %4.0fpx | -\n",
                       i + 1, side, t.nick.c_str(), t.dist,
                       t.head_2d.x, t.head_2d.y, t.box_h);
            } else {
                printf(" %3zu | SAU_LUNG | %-16s | %5.1fm |       -       |    -  | -\n",
                       i + 1, t.nick.c_str(), t.dist);
            }
        }

        printf("-------------------------------------------------------------------------------------\n");
        printf("Trong man hinh: %d / %zu muc tieu | Team cua ban: %d\n",
               visible_cnt, targets.size(), my_team);
        fflush(stdout);
        usleep(100000); // 100ms (~10 lan/giay)
    }

    printf("\n[+] Da dung ff_reader an toan.\n");
    return 0;
}
