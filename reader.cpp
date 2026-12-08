#include <algorithm>
#include <cerrno>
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

// Doc chuoi Il2CppString (UTF-16LE): length o +0x10, ky tu bat dau o +0x14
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

        // Luu phan doan header ELF (r--p, offset 0) gan nhat
        if (perms[0] == 'r' && perms[2] != 'x' && offset == 0) {
            last_ro_zero = static_cast<uintptr_t>(start);
        }

        // Gap phan doan ma thuc thi (r-xp) -> phan doan r--p ngay truoc no la base thuc
        if (perms[0] == 'r' && perms[2] == 'x') {
            if (offset == 0) return static_cast<uintptr_t>(start);
            if (last_ro_zero != 0) return last_ro_zero;
        }
    }
    return fallback;
}
void probe_match_data(pid_t pid, uintptr_t il2cpp_base) {
    constexpr uintptr_t RVA_GAMEFACADE_GOT = 0xA72E4E0;

    // Giai tham chieu GOT -> Il2CppClass* -> static_fields (+0xB8)
    uintptr_t slot_val = read_val<uintptr_t>(pid, il2cpp_base + RVA_GAMEFACADE_GOT);
    uintptr_t cls_ptr  = read_val<uintptr_t>(pid, slot_val);
    uintptr_t statics  = read_val<uintptr_t>(pid, cls_ptr + 0xB8);

    // Du phong neu slot_val da tro thang vao Il2CppClass* (khong qua GOT)
    if (untag_ptr(statics) < 0x10000 && untag_ptr(slot_val) >= 0x10000) {
        uintptr_t alt_statics = read_val<uintptr_t>(pid, slot_val + 0xB8);
        if (untag_ptr(alt_statics) >= 0x10000) {
            cls_ptr = slot_val;
            statics = alt_statics;
            printf("[*] Dung che do tro thang (khong qua GOT)\n");
        }
    }

    uintptr_t curGame   = read_val<uintptr_t>(pid, statics + 0x0); // BaseGame CurrentGame
    uintptr_t matchGame = read_val<uintptr_t>(pid, statics + 0x8); // MatchGame CurrentMatchGame
    if (untag_ptr(matchGame) < 0x10000) matchGame = curGame;

    uintptr_t matchObj = read_val<uintptr_t>(pid, matchGame + 0x90); // JMAGGLCNGIG m_Match
    uintptr_t localPlr = read_val<uintptr_t>(pid, matchObj + 0xD8);  // Player MHJCLOPOBAA

    printf("[+] slot=0x%lx | cls=0x%lx | statics=0x%lx\n",
           (unsigned long)slot_val, (unsigned long)cls_ptr, (unsigned long)statics);
    printf("[+] CurrentGame=0x%lx | MatchGame=0x%lx | m_Match=0x%lx\n",
           (unsigned long)curGame, (unsigned long)matchGame, (unsigned long)matchObj);
    printf("[+] LocalPlayer=0x%lx\n", (unsigned long)localPlr);

    if (untag_ptr(localPlr) < 0x10000) {
        printf("[-] LocalPlayer dang bang 0. Hay dam bao ban da vao Khu Huan Luyen (khong o sanh)!\n");
        return;
    }

    uintptr_t local_klass = untag_ptr(read_val<uintptr_t>(pid, localPlr));
    bool is_dead          = read_val<uint8_t>(pid, localPlr + 0x7C) != 0;
    int32_t team          = read_val<int32_t>(pid, localPlr + 0x430);
    uintptr_t name_ptr    = read_val<uintptr_t>(pid, localPlr + 0x498);
    bool is_bot           = read_val<uint8_t>(pid, localPlr + 0x4A0) != 0;
    std::string nick      = read_il2cpp_string(pid, name_ptr);

    printf("[+] LocalPlayer -> Nick='%s' | Team=%d | IsDead=%d | Bot=%d | Klass=0x%lx\n",
           nick.c_str(), team, is_dead ? 1 : 0, is_bot ? 1 : 0, (unsigned long)local_klass);

    // Danh sach cac offset Dictionary`2 trong lop JMAGGLCNGIG (m_Match)
    const uintptr_t dict_offsets[] = {
        0x98, 0xB8,
        0x118, 0x120, 0x128, 0x130, 0x138, 0x140, 0x148, 0x150,
        0x168, 0x170, 0x178, 0x180, 0x188, 0x190, 0x198, 0x1A0, 0x1A8
    };

    printf("\n[*] Dang quet cac Dictionary trong m_Match...\n");
    uintptr_t local_clean = untag_ptr(localPlr);

    for (uintptr_t off : dict_offsets) {
        uintptr_t dict = read_val<uintptr_t>(pid, matchObj + off);
        if (untag_ptr(dict) < 0x10000) continue;

        uintptr_t entries = read_val<uintptr_t>(pid, dict + 0x18);
        int32_t count     = read_val<int32_t>(pid, dict + 0x20);
        if (untag_ptr(entries) < 0x10000 || count <= 0 || count > 250) continue;

        size_t scan_bytes = std::min<size_t>(static_cast<size_t>(count) * 48 + 128, 8192);
        std::vector<uint8_t> raw(scan_bytes);
        if (!read_mem(pid, entries + 0x20, raw.data(), raw.size())) continue;

        int local_at = -1;
        std::vector<int> player_positions;
        std::vector<uintptr_t> player_ptrs;

        for (size_t i = 0; i + 8 <= raw.size(); i += 8) {
            uintptr_t val = untag_ptr(*reinterpret_cast<uintptr_t *>(raw.data() + i));
            if (val < 0x10000000ULL || (val & 0x7) != 0) continue;
            if (val == local_clean) {
                local_at = static_cast<int>(i);
            }
            if (local_klass >= 0x10000) {
                uintptr_t k = untag_ptr(read_val<uintptr_t>(pid, val));
                if (k == local_klass) {
                    player_positions.push_back(static_cast<int>(i));
                    player_ptrs.push_back(val);
                }
            }
        }

        printf("  m_Match + 0x%03lx -> count=%3d | LocalPlayer: %-3s (off=%4d) | cung Klass: %zu\n",
               (unsigned long)off, count, (local_at >= 0 ? "CO" : "khong"),
               local_at, player_positions.size());

        // Neu tim thay danh sach Player, in vi tri 5 phan tu dau de tinh chinh xac stride
        if (local_at >= 0 || player_positions.size() >= 2) {
            size_t show = std::min<size_t>(player_positions.size(), 5);
            for (size_t j = 0; j < show; ++j) {
                uintptr_t p = player_ptrs[j];
                std::string pn = read_il2cpp_string(pid, read_val<uintptr_t>(pid, p + 0x498));
                int32_t pt     = read_val<int32_t>(pid, p + 0x430);
                int pd         = read_val<uint8_t>(pid, p + 0x7C) != 0 ? 1 : 0;
                int pb         = read_val<uint8_t>(pid, p + 0x4A0) != 0 ? 1 : 0;
                int diff       = (j > 0) ? (player_positions[j] - player_positions[j - 1]) : 0;
                printf("      [%zu] byte=%4d (+%2d) | ptr=0x%lx | Nick='%s' | Team=%d | Dead=%d | Bot=%d\n",
                       j, player_positions[j], diff, (unsigned long)p, pn.c_str(), pt, pd, pb);
            }
        }
    }
}

int main() {
    pid_t pid = find_pid("com.dts.freefireth");
    if (pid <= 0) {
        printf("[-] Khong tim thay tien trinh com.dts.freefireth (hay mo game truoc)\n");
        return 1;
    }

    uintptr_t base = find_module_base(pid, "libil2cpp.so");
    printf("[+] PID = %d | libil2cpp.so base = 0x%lx\n", pid, static_cast<unsigned long>(base));
    if (base == 0) return 1;

    uint32_t magic = 0;
    if (!read_mem(pid, base, &magic, sizeof(magic), true) || magic != 0x464C457F) {
        printf("[-] Loi doc ELF Magic: 0x%08X\n", magic);
        return 1;
    }
    printf("[+] ELF Magic = 0x%08X (CHUAN)\n\n", magic);

    probe_match_data(pid, base);
    return 0;
}
