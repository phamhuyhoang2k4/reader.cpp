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

// Bo Offset da xac thuc hoan toan o Chang 1 & Chang 2
namespace Offsets {
    constexpr uintptr_t GAMEFACADE_GOT  = 0xA72E4E0;
    constexpr uintptr_t STATIC_FIELDS   = 0xB8;
    constexpr uintptr_t CUR_MATCH_GAME  = 0x8;
    constexpr uintptr_t M_MATCH         = 0x90;
    constexpr uintptr_t LOCAL_PLAYER    = 0xD8;
    constexpr uintptr_t PLAYER_DICT     = 0x148;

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

struct PlayerInfo {
    uintptr_t ptr;
    std::string nick;
    int32_t team;
    bool is_dead;
    bool is_bot;
    Vec3 pos;
    float dist;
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

        // Xoa man hinh terminal va dua con tro ve goc tren trai
        printf("\033[2J\033[H");
        printf("=== FF_READER LIVE (PID=%d | Nhan Ctrl+C de dung) ===\n", pid);

        uintptr_t matchGame = read_val<uintptr_t>(pid, statics + Offsets::CUR_MATCH_GAME);
        uintptr_t matchObj  = is_valid_ptr(matchGame) ? read_val<uintptr_t>(pid, matchGame + Offsets::M_MATCH) : 0;
        uintptr_t localPlr  = is_valid_ptr(matchObj)  ? untag_ptr(read_val<uintptr_t>(pid, matchObj + Offsets::LOCAL_PLAYER)) : 0;

        if (!is_valid_ptr(localPlr)) {
            printf("[*] Dang cho vao tran / Khu Huan Luyen...\n");
            fflush(stdout);
            usleep(500000);
            continue;
        }

        Vec3 my_pos{};
        if (!get_player_world_pos(pid, localPlr, my_pos)) {
            printf("[*] Dang doi khoi tao Transform LocalPlayer...\n");
            fflush(stdout);
            usleep(250000);
            continue;
        }

        uintptr_t local_klass = untag_ptr(read_val<uintptr_t>(pid, localPlr));
        int32_t my_team       = read_val<int32_t>(pid, localPlr + Offsets::PLR_TEAM_INDEX);
        std::string my_nick   = read_il2cpp_string(pid, read_val<uintptr_t>(pid, localPlr + Offsets::PLR_NICKNAME));

        printf("[ME] %-16s | Team=%d | Pos(%7.2f, %6.2f, %7.2f)\n",
               my_nick.c_str(), my_team, my_pos.x, my_pos.y, my_pos.z);
        printf("--------------------------------------------------------------------------\n");
        printf(" STT | LOAI  | TEN              | TEAM | BOT | TOA DO (X, Y, Z)         | K/C\n");
        printf("--------------------------------------------------------------------------\n");

        auto raw_players = get_players(pid, matchObj, local_klass);
        std::vector<PlayerInfo> targets;
        targets.reserve(raw_players.size());

        for (uintptr_t p : raw_players) {
            if (p == localPlr) continue;
            bool is_dead = read_val<uint8_t>(pid, p + Offsets::PLR_IS_DEAD) != 0;
            if (is_dead) continue;

            Vec3 pos{};
            if (!get_player_world_pos(pid, p, pos)) continue;

            PlayerInfo info{};
            info.ptr     = p;
            info.nick    = read_il2cpp_string(pid, read_val<uintptr_t>(pid, p + Offsets::PLR_NICKNAME));
            info.team    = read_val<int32_t>(pid, p + Offsets::PLR_TEAM_INDEX);
            info.is_dead = is_dead;
            info.is_bot  = read_val<uint8_t>(pid, p + Offsets::PLR_IS_BOT) != 0;
            info.pos     = pos;
            info.dist    = vec3_dist(my_pos, pos);
            targets.push_back(std::move(info));
        }

        // Sap xep muc tieu tu gan nhat den xa nhat
        std::sort(targets.begin(), targets.end(),
                  [](const PlayerInfo &a, const PlayerInfo &b) { return a.dist < b.dist; });

        for (size_t i = 0; i < targets.size(); ++i) {
            const auto &t = targets[i];
            const char *tag = (my_team != 0 && t.team == my_team) ? "ALLY " : "ENEMY";
            printf(" %3zu | %s | %-16s | %4d |  %d  | (%7.1f, %5.1f, %7.1f) | %6.1fm\n",
                   i + 1, tag, t.nick.c_str(), t.team, t.is_bot ? 1 : 0,
                   t.pos.x, t.pos.y, t.pos.z, t.dist);
        }

        printf("--------------------------------------------------------------------------\n");
        printf("Tong muc tieu con song: %zu\n", targets.size());
        fflush(stdout);
        usleep(150000); // 150ms (~6-7 lan/giay)
    }

    printf("\n[+] Da dung ff_reader an toan.\n");
    return 0;
}
