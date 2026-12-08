#include <algorithm>
#include <cerrno>
#include <cmath>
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

struct Vec3 {
    float x, y, z;
};

struct TransformTRS {
    float px, py, pz, pw; // localPosition
    float rx, ry, rz, rw; // localRotation (quaternion)
    float sx, sy, sz, sw; // localScale
};
static_assert(sizeof(TransformTRS) == 48, "TransformTRS must be 48 bytes");

struct DictEntry24 {
    int32_t hashCode;
    int32_t next;
    uint64_t key;
    uintptr_t value;
};
static_assert(sizeof(DictEntry24) == 24, "DictEntry24 must be 24 bytes");

struct TransformLayout {
    uintptr_t go_off  = 0;
    uintptr_t arr_off = 0;
    uintptr_t ta_off  = 0;
    uintptr_t h_off   = 0;
    bool valid        = false;
};

static uintptr_t untag_ptr(uintptr_t addr) {
    return addr & 0x00FFFFFFFFFFFFFFULL;
}

static bool is_valid_ptr(uintptr_t addr) {
    uintptr_t p = untag_ptr(addr);
    return p >= 0x10000000ULL && (p & 0x7ULL) == 0;
}

bool read_mem(pid_t pid, uintptr_t addr, void *buf, size_t size, bool log_err = false) {
    uintptr_t clean_addr = untag_ptr(addr);
    if (clean_addr < 0x10000 || !buf || size == 0) return false;

    struct iovec local  = { buf, size };
    struct iovec remote = { reinterpret_cast<void *>(clean_addr), size };
    ssize_t n = process_vm_readv(pid, &local, 1, &remote, 1, 0);
    if (n != static_cast<ssize_t>(size)) {
        if (log_err) {
            printf("[-] process_vm_readv loi tai 0x%lx: ret=%zd | errno=%d (%s)\n",
                   static_cast<unsigned long>(clean_addr), n, errno, strerror(errno));
        }
        return false;
    }
    return true;
}

template <typename T>
T read_val(pid_t pid, uintptr_t addr) {
    T val{};
    read_mem(pid, addr, &val, sizeof(T));
    return val;
}

std::string read_il2cpp_string(pid_t pid, uintptr_t str_ptr) {
    if (untag_ptr(str_ptr) < 0x10000) return "";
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

std::vector<uintptr_t> get_players(pid_t pid, uintptr_t matchObj, uintptr_t local_klass) {
    std::vector<uintptr_t> players;
    uintptr_t dict = read_val<uintptr_t>(pid, matchObj + 0x148);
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
        if (local_klass >= 0x10000 && untag_ptr(read_val<uintptr_t>(pid, p)) != local_klass) continue;
        players.push_back(p);
    }
    return players;
}

// Tu dong do bo offset Native Unity: m_CachedPtr -> GameObject -> Transform -> TransformHierarchy
TransformLayout detect_transform_layout(pid_t pid, uintptr_t cached_ptr) {
    TransformLayout lay{};
    if (!is_valid_ptr(cached_ptr)) return lay;

    const uintptr_t go_offs[]  = { 0x30, 0x28, 0x38, 0x20, 0x40 };
    const uintptr_t arr_offs[] = { 0x30, 0x28, 0x38, 0x40, 0x48 };
    const uintptr_t ta_offs[]  = { 0x38, 0x40, 0x48, 0x30, 0x50 };
    const uintptr_t h_offs[]   = { 0x18, 0x20, 0x28, 0x30, 0x38 };

    uintptr_t found_go = 0;
    uintptr_t found_tf = 0;

    for (uintptr_t go_off : go_offs) {
        uintptr_t go = untag_ptr(read_val<uintptr_t>(pid, cached_ptr + go_off));
        if (!is_valid_ptr(go)) continue;

        for (uintptr_t arr_off : arr_offs) {
            uintptr_t arr = untag_ptr(read_val<uintptr_t>(pid, go + arr_off));
            if (!is_valid_ptr(arr)) continue;

            // Component[0] luon la Transform: ComponentPair = { typeIndex (8B), Component* (8B) }
            uintptr_t tf = untag_ptr(read_val<uintptr_t>(pid, arr + 0x08));
            if (!is_valid_ptr(tf) || tf == untag_ptr(cached_ptr)) continue;

            // Xac thuc vong lap: Transform->m_GameObject phai tro ve dung GameObject
            uintptr_t back_go = untag_ptr(read_val<uintptr_t>(pid, tf + go_off));
            if (back_go == go) {
                lay.go_off  = go_off;
                lay.arr_off = arr_off;
                found_go    = go;
                found_tf    = tf;
                break;
            }
        }
        if (found_tf != 0) break;
    }

    if (found_tf == 0) {
        printf("[-] Khong do duoc GameObject/Transform tu m_CachedPtr=0x%lx. Dump 16 qword dau:\n",
               (unsigned long)cached_ptr);
        for (uintptr_t o = 0; o < 0x80; o += 8) {
            printf("    +0x%02lx: 0x%016lx\n", (unsigned long)o,
                   (unsigned long)read_val<uintptr_t>(pid, cached_ptr + o));
        }
        return lay;
    }

    printf("[+] Da khoa GameObject=0x%lx (go_off=+0x%lx) | Transform=0x%lx (arr_off=+0x%lx)\n",
           (unsigned long)found_go, (unsigned long)lay.go_off,
           (unsigned long)found_tf, (unsigned long)lay.arr_off);

    for (uintptr_t ta_off : ta_offs) {
        uintptr_t hierarchy = untag_ptr(read_val<uintptr_t>(pid, found_tf + ta_off));
        int32_t idx         = read_val<int32_t>(pid, found_tf + ta_off + 8);
        if (!is_valid_ptr(hierarchy) || idx < 0 || idx > 2048) continue;

        for (uintptr_t h_off : h_offs) {
            uintptr_t trs_arr = untag_ptr(read_val<uintptr_t>(pid, hierarchy + h_off));
            uintptr_t par_arr = untag_ptr(read_val<uintptr_t>(pid, hierarchy + h_off + 8));
            if (!is_valid_ptr(trs_arr) || untag_ptr(par_arr) < 0x10000000ULL || (par_arr & 0x3ULL) != 0) continue;

            TransformTRS trs{};
            int32_t parent = -999;
            if (!read_mem(pid, trs_arr + static_cast<uintptr_t>(idx) * sizeof(TransformTRS), &trs, sizeof(trs))) continue;
            if (!read_mem(pid, par_arr + static_cast<uintptr_t>(idx) * sizeof(int32_t), &parent, sizeof(parent))) continue;

            if (parent != -1 && (parent < 0 || parent >= idx)) continue;

            float q_norm = trs.rx * trs.rx + trs.ry * trs.ry + trs.rz * trs.rz + trs.rw * trs.rw;
            if (!std::isfinite(q_norm) || q_norm < 0.90f || q_norm > 1.10f) continue;

            if (!std::isfinite(trs.sx) || !std::isfinite(trs.sy) || !std::isfinite(trs.sz)) continue;
            if (std::fabs(trs.sx) < 0.001f || std::fabs(trs.sx) > 1000.0f) continue;
            if (!std::isfinite(trs.px) || !std::isfinite(trs.py) || !std::isfinite(trs.pz)) continue;
            if (std::fabs(trs.px) > 50000.0f || std::fabs(trs.py) > 50000.0f || std::fabs(trs.pz) > 50000.0f) continue;

            lay.ta_off = ta_off;
            lay.h_off  = h_off;
            lay.valid  = true;
            printf("[+] Da khoa TransformHierarchy=0x%lx (ta_off=+0x%lx, h_off=+0x%lx, idx=%d, parent=%d)\n",
                   (unsigned long)hierarchy, (unsigned long)ta_off, (unsigned long)h_off, idx, parent);
            return lay;
        }
    }

    printf("[-] Tim thay Transform=0x%lx nhung chua do ra Hierarchy. Dump 16 qword dau cua Transform:\n",
           (unsigned long)found_tf);
    for (uintptr_t o = 0; o < 0x80; o += 8) {
        printf("    +0x%02lx: 0x%016lx\n", (unsigned long)o,
               (unsigned long)read_val<uintptr_t>(pid, found_tf + o));
    }
    return lay;
}

bool get_player_world_pos(pid_t pid, uintptr_t player_ptr, const TransformLayout &lay, Vec3 &out) {
    if (!lay.valid) return false;
    uintptr_t cached = untag_ptr(read_val<uintptr_t>(pid, player_ptr + 0x10));
    if (!is_valid_ptr(cached)) return false;

    uintptr_t go  = untag_ptr(read_val<uintptr_t>(pid, cached + lay.go_off));
    uintptr_t arr = untag_ptr(read_val<uintptr_t>(pid, go + lay.arr_off));
    uintptr_t tf  = untag_ptr(read_val<uintptr_t>(pid, arr + 0x08));
    if (!is_valid_ptr(tf)) return false;

    uintptr_t hierarchy = untag_ptr(read_val<uintptr_t>(pid, tf + lay.ta_off));
    int32_t idx         = read_val<int32_t>(pid, tf + lay.ta_off + 8);
    if (!is_valid_ptr(hierarchy) || idx < 0 || idx > 4096) return false;

    uintptr_t trs_arr = untag_ptr(read_val<uintptr_t>(pid, hierarchy + lay.h_off));
    uintptr_t par_arr = untag_ptr(read_val<uintptr_t>(pid, hierarchy + lay.h_off + 8));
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

int main() {
    pid_t pid = find_pid("com.dts.freefireth");
    if (pid <= 0) {
        printf("[-] Khong tim thay tien trinh com.dts.freefireth\n");
        return 1;
    }

    uintptr_t base = find_module_base(pid, "libil2cpp.so");
    uint32_t magic = 0;
    if (base == 0 || !read_mem(pid, base, &magic, sizeof(magic), true) || magic != 0x464C457F) {
        printf("[-] Loi doc ELF Magic\n");
        return 1;
    }

    uintptr_t slot      = read_val<uintptr_t>(pid, base + 0xA72E4E0);
    uintptr_t cls       = read_val<uintptr_t>(pid, slot);
    uintptr_t statics   = read_val<uintptr_t>(pid, cls + 0xB8);
    uintptr_t matchGame = read_val<uintptr_t>(pid, statics + 0x8);
    uintptr_t matchObj  = read_val<uintptr_t>(pid, matchGame + 0x90);
    uintptr_t localPlr  = untag_ptr(read_val<uintptr_t>(pid, matchObj + 0xD8));

    if (!is_valid_ptr(localPlr)) {
        printf("[-] LocalPlayer=0. Hay vao Khu Huan Luyen truoc.\n");
        return 1;
    }

    uintptr_t cached_ptr = read_val<uintptr_t>(pid, localPlr + 0x10);
    TransformLayout lay = detect_transform_layout(pid, cached_ptr);
    if (!lay.valid) return 1;

    Vec3 my_pos1{}, my_pos2{};
    if (!get_player_world_pos(pid, localPlr, lay, my_pos1)) {
        printf("[-] Khong doc duoc toa do LocalPlayer.\n");
        return 1;
    }
    printf("\n[+] Vi tri ban dau [ME]: (%.2f, %.2f, %.2f)\n", my_pos1.x, my_pos1.y, my_pos1.z);

    printf(">>> HAY CHAY NHAN VAT DI 5-10 MET TRONG 4 GIAY... <<<\n");
    for (int s = 4; s >= 1; --s) {
        printf("  Con %d giay...\n", s);
        fflush(stdout);
        sleep(1);
    }

    if (get_player_world_pos(pid, localPlr, lay, my_pos2)) {
        printf("[+] Vi tri sau khi chay [ME]: (%.2f, %.2f, %.2f) | Da dich chuyen: %.2fm\n\n",
               my_pos2.x, my_pos2.y, my_pos2.z, vec3_dist(my_pos1, my_pos2));
    }

    uintptr_t local_klass = untag_ptr(read_val<uintptr_t>(pid, localPlr));
    auto players = get_players(pid, matchObj, local_klass);

    printf("[+] Danh sach %zu nguoi choi kem toa do 3D & khoang cach:\n", players.size());
    for (size_t i = 0; i < players.size(); ++i) {
        uintptr_t p = players[i];
        std::string nick = read_il2cpp_string(pid, read_val<uintptr_t>(pid, p + 0x498));
        int32_t team     = read_val<int32_t>(pid, p + 0x430);
        int dead         = read_val<uint8_t>(pid, p + 0x7C) != 0 ? 1 : 0;
        bool is_me       = (p == localPlr);

        Vec3 pos{};
        if (get_player_world_pos(pid, p, lay, pos)) {
            float dist = vec3_dist(my_pos2, pos);
            printf("  [%2zu] %s %-16s | Team=%d | Dead=%d | Pos(%7.2f, %6.2f, %7.2f) | Dist=%6.2fm\n",
                   i, is_me ? "[ME]" : "    ", nick.c_str(), team, dead,
                   pos.x, pos.y, pos.z, dist);
        } else {
            printf("  [%2zu] %s %-16s | Team=%d | Dead=%d | Pos=(loi doc)\n",
                   i, is_me ? "[ME]" : "    ", nick.c_str(), team, dead);
        }
    }
    return 0;
}
