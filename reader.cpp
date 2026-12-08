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

bool read_mem(pid_t pid, uintptr_t addr, void *buf, size_t size) {
    if (addr < 0x10000 || !buf || size == 0) return false;
    struct iovec local  = { buf, size };
    struct iovec remote = { reinterpret_cast<void *>(addr), size };
    ssize_t n = process_vm_readv(pid, &local, 1, &remote, 1, 0);
    if (n != static_cast<ssize_t>(size)) {
        printf("[-] process_vm_readv loi: ret=%zd | errno=%d (%s)\n", n, errno, strerror(errno));
        return false;
    }
    return true;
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
    while (std::getline(maps, line)) {
        if (line.find(mod_name) != std::string::npos) {
            auto dash = line.find('-');
            if (dash != std::string::npos) {
                return std::stoull(line.substr(0, dash), nullptr, 16);
            }
        }
    }
    return 0;
}

int main() {
    pid_t pid = find_pid("com.dts.freefireth");
    if (pid <= 0) {
        printf("[-] Khong tim thay tien trinh com.dts.freefireth (hay mo game truoc)\n");
        return 1;
    }

    uintptr_t base = find_module_base(pid, "libil2cpp.so");
    printf("[+] PID = %d | libil2cpp.so base = 0x%lx\n", pid, static_cast<unsigned long>(base));
    if (base == 0) {
        printf("[-] Khong thay libil2cpp.so trong /proc/%d/maps\n", pid);
        return 1;
    }

    uint32_t magic = 0;
    if (read_mem(pid, base, &magic, sizeof(magic))) {
        printf("[+] ELF Magic = 0x%08X %s\n", magic, (magic == 0x464C457F) ? "(CHUAN - THONG LUONG)" : "(SAI HEADER)");
    }
    return 0;
}