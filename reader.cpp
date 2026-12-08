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

struct DictEntry24 {
    int32_t hashCode;
    int32_t next;
    uint64_t key;
    uintptr_t value;
};
static_assert(sizeof(DictEntry24) == 24, "DictEntry24 must be 24 bytes");

static uintptr_t untag_ptr(uintptr_t addr) {
    return addr & 0x00FFFFFFFFFFFFFFULL;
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

static bool is_valid_vec3(const Vec3 &v) {
    if (!std::isfinite(v.x) || !std::isfinite(v.y) || !std::isfinite(v.z)) return false;
    if (std::fabs(v.x) > 10000.0f || std::fabs(v.y) > 10000.0f || std::fabs(v.z) > 10000.0f) return false;
    return (v.x * v.x + v.y * v.y + v.z * v.z) > 0.01f;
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
    if (untag_ptr(dict) < 0x10000) return players;

    uintptr_t entries = read_val<uintptr_t>(pid, dict + 0x18);
    int32_t count     = read_val<int32_t>(pid, dict + 0x20);
    if (untag_ptr(entries) < 0x10000 || count <= 0 || count > 250) return players;

    int32_t max_len = read_val<int32_t>(pid, entries + 0x18);
    if (max_len > 0 && count > max_len) count = max_len;

    std::vector<DictEntry24> buf(static_cast<size_t>(count));
    if (!read_mem(pid, entries + 0x20, buf.data(), buf.size() * sizeof(DictEntry24))) return players;

    for (const auto &e : buf) {
        if (e.hashCode < 0) continue;
        uintptr_t p = untag_ptr(e.value);
        if (p < 0x10000000ULL) continue;
        if (local_klass >= 0x10000 && untag_ptr(read_val<uintptr_t>(pid, p)) != local_klass) continue;
        players.push_back(p);
    }
    return players;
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

    // Chuoi con tro da xac thuc o Moc 2.2
    uintptr_t slot      = read_val<uintptr_t>(pid, base + 0xA72E4E0);
    uintptr_t cls       = read_val<uintptr_t>(pid, slot);
    uintptr_t statics   = read_val<uintptr_t>(pid, cls + 0xB8);
    uintptr_t matchGame = read_val<uintptr_t>(pid, statics + 0x8);
    uintptr_t matchObj  = read_val<uintptr_t>(pid, matchGame + 0x90);
    uintptr_t localPlr  = untag_ptr(read_val<uintptr_t>(pid, matchObj + 0xD8));

    if (localPlr < 0x10000) {
        printf("[-] LocalPlayer=0. Hay vao Khu Huan Luyen truoc.\n");
        return 1;
    }

    uintptr_t local_klass = untag_ptr(read_val<uintptr_t>(pid, localPlr));
    auto players = get_players(pid, matchObj, local_klass);

    printf("[+] Tim thay %zu nguoi choi tu m_Match + 0x148:\n", players.size());
    std::vector<uintptr_t> others;
    for (size_t i = 0; i < players.size(); ++i) {
        uintptr_t p = players[i];
        std::string nick = read_il2cpp_string(pid, read_val<uintptr_t>(pid, p + 0x498));
        int32_t team = read_val<int32_t>(pid, p + 0x430);
        int dead     = read_val<uint8_t>(pid, p + 0x7C) != 0 ? 1 : 0;
        int bot      = read_val<uint8_t>(pid, p + 0x4A0) != 0 ? 1 : 0;
        bool is_me   = (p == localPlr);
        if (!is_me && !dead) others.push_back(p);
        printf("  [%2zu] %s 0x%lx | Nick='%s' | Team=%d | Dead=%d | Bot=%d\n",
               i, is_me ? "[ME] " : "     ", (unsigned long)p, nick.c_str(), team, dead, bot);
    }

    // Kiem tra nhanh con tro Transform / HeadNode cua LocalPlayer cho Chang 3
    uintptr_t cached_ptr = read_val<uintptr_t>(pid, localPlr + 0x10);
    uintptr_t head_node  = read_val<uintptr_t>(pid, localPlr + 0xA00);
    uintptr_t tf_ae0     = read_val<uintptr_t>(pid, localPlr + 0xAE0);
    printf("\n[*] Ptr check: +0x10(m_CachedPtr)=0x%lx | +0xA00(HeadNode)=0x%lx | +0xAE0(TF)=0x%lx\n",
           (unsigned long)cached_ptr, (unsigned long)head_node, (unsigned long)tf_ae0);

    // Chup nhanh 3072 byte cua LocalPlayer de tim offset Vector3 toa do thuc
    constexpr size_t SNAP_SIZE = 0xC00;
    std::vector<uint8_t> snap1(SNAP_SIZE), snap2(SNAP_SIZE);
    if (!read_mem(pid, localPlr, snap1.data(), SNAP_SIZE, true)) return 1;

    printf("\n>>> HAY CHAY NHAN VAT DI KHOANG 5-10 MET TRONG 4 GIAY... <<<\n");
    for (int s = 4; s >= 1; --s) {
        printf("  Con %d giay...\n", s);
        fflush(stdout);
        sleep(1);
    }

    if (!read_mem(pid, localPlr, snap2.data(), SNAP_SIZE, true)) return 1;

    printf("\n[*] Cac offset Vector3 thay doi theo buoc chay (1.5m - 80m):\n");
    int found = 0;
    for (size_t off = 0x10; off + 12 <= SNAP_SIZE; off += 4) {
        Vec3 v1{}, v2{};
        std::memcpy(&v1, snap1.data() + off, 12);
        std::memcpy(&v2, snap2.data() + off, 12);
        if (!is_valid_vec3(v1) || !is_valid_vec3(v2)) continue;

        // Loai bo vector don vi (huong nhin / goc xoay)
        float n1 = std::sqrt(v1.x * v1.x + v1.y * v1.y + v1.z * v1.z);
        float n2 = std::sqrt(v2.x * v2.x + v2.y * v2.y + v2.z * v2.z);
        if (std::fabs(n1 - 1.0f) < 0.05f && std::fabs(n2 - 1.0f) < 0.05f) continue;

        float moved = vec3_dist(v1, v2);
        if (moved < 1.5f || moved > 80.0f) continue;

        printf("  +0x%03zx | Truoc:(%7.2f, %7.2f, %7.2f) -> Sau:(%7.2f, %7.2f, %7.2f) | Dich: %.2fm\n",
               off, v1.x, v1.y, v1.z, v2.x, v2.y, v2.z, moved);

        // Doi chieu tren toi da 2 nguoi choi khac o cung offset
        size_t check_n = std::min<size_t>(others.size(), 2);
        for (size_t j = 0; j < check_n; ++j) {
            Vec3 ov = read_val<Vec3>(pid, others[j] + off);
            if (is_valid_vec3(ov)) {
                printf("          -> Other[%zu]: (%7.2f, %7.2f, %7.2f) | Dist=%.2fm\n",
                       j, ov.x, ov.y, ov.z, vec3_dist(v2, ov));
            }
        }
        ++found;
    }

    if (found == 0) {
        printf("[-] Khong thay Vector3 truc tiep nao thay doi trong Player (0x0..0xC00).\n");
        printf("    (Co the nhan vat chua chay, hoac toa do nam ben trong Unity Transform +0x10 / +0xAE0)\n");
    }
    return 0;
}
