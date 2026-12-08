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

namespace Offsets {
    constexpr uintptr_t GAMEFACADE_GOT  = 0xA72E4E0;
    constexpr uintptr_t STATIC_FIELDS   = 0xB8;
    constexpr uintptr_t CUR_MATCH_GAME  = 0x8;
    constexpr uintptr_t M_MATCH         = 0x90;
    constexpr uintptr_t CAM_MGR         = 0xD8;
    constexpr uintptr_t LOCAL_PLAYER    = 0xD8;
    constexpr uintptr_t PLAYER_DICT     = 0x148;

    constexpr uintptr_t PLR_CACHED_PTR  = 0x10;
    constexpr uintptr_t PLR_IS_DEAD     = 0x7C;
    constexpr uintptr_t PLR_NICKNAME    = 0x498;
    constexpr uintptr_t PLR_FOLLOW_CAM  = 0x690;

    constexpr uintptr_t CAM_MGR_CAM1    = 0x20;
    constexpr uintptr_t CAM_MGR_CAM2    = 0x28;
    constexpr uintptr_t CAM_BASE_CAM    = 0x30;

    constexpr uintptr_t UNITY_GO        = 0x30;
    constexpr uintptr_t UNITY_COMP_ARR  = 0x30;
    constexpr uintptr_t UNITY_TF_ACCESS = 0x38;
    constexpr uintptr_t UNITY_HIER_TRS  = 0x18;
}

constexpr float SCREEN_W = 1520.0f;
constexpr float SCREEN_H = 720.0f;

struct Vec3 {
    float x, y, z;
};

struct TransformTRS {
    float px, py, pz, pw;
    float rx, ry, rz, rw;
    float sx, sy, sz, sw;
};

struct DictEntry24 {
    int32_t hashCode;
    int32_t next;
    uint64_t key;
    uintptr_t value;
};

struct CamCandidate {
    const char *label;
    uintptr_t cs_ptr;
    uintptr_t native_ptr;
    std::vector<uint8_t> snap1;
    std::vector<uint8_t> snap2;
};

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

bool project_point(const float m[16], bool col_major, const Vec3 &p, float &sx, float &sy, float &w) {
    float x, y;
    if (col_major) {
        x = p.x * m[0] + p.y * m[4] + p.z * m[8]  + m[12];
        y = p.x * m[1] + p.y * m[5] + p.z * m[9]  + m[13];
        w = p.x * m[3] + p.y * m[7] + p.z * m[11] + m[15];
    } else {
        x = p.x * m[0]  + p.y * m[1]  + p.z * m[2]  + m[3];
        y = p.x * m[4]  + p.y * m[5]  + p.z * m[6]  + m[7];
        w = p.x * m[12] + p.y * m[13] + p.z * m[14] + m[15];
    }
    if (!std::isfinite(x) || !std::isfinite(y) || !std::isfinite(w) || w <= 0.1f) return false;
    float ndc_x = x / w;
    float ndc_y = y / w;
    sx = (SCREEN_W * 0.5f) * (1.0f + ndc_x);
    sy = (SCREEN_H * 0.5f) * (1.0f - ndc_y);
    return std::isfinite(sx) && std::isfinite(sy);
}

int main() {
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

    uintptr_t slot      = read_val<uintptr_t>(pid, base + Offsets::GAMEFACADE_GOT);
    uintptr_t cls       = read_val<uintptr_t>(pid, slot);
    uintptr_t statics   = read_val<uintptr_t>(pid, cls + Offsets::STATIC_FIELDS);
    uintptr_t matchGame = read_val<uintptr_t>(pid, statics + Offsets::CUR_MATCH_GAME);
    uintptr_t matchObj  = is_valid_ptr(matchGame) ? read_val<uintptr_t>(pid, matchGame + Offsets::M_MATCH) : 0;
    uintptr_t localPlr  = is_valid_ptr(matchObj)  ? untag_ptr(read_val<uintptr_t>(pid, matchObj + Offsets::LOCAL_PLAYER)) : 0;

    if (!is_valid_ptr(localPlr)) {
        printf("[-] LocalPlayer=0. Hay vao Khu Huan Luyen truoc.\n");
        return 1;
    }

    Vec3 my_pos{};
    if (!get_player_world_pos(pid, localPlr, my_pos)) {
        printf("[-] Khong doc duoc toa do LocalPlayer.\n");
        return 1;
    }

    // Thu thap cac nguon UnityEngine.Camera
    uintptr_t cam_mgr    = untag_ptr(read_val<uintptr_t>(pid, matchGame + Offsets::CAM_MGR));
    uintptr_t follow_cam = untag_ptr(read_val<uintptr_t>(pid, localPlr + Offsets::PLR_FOLLOW_CAM));

    uintptr_t c1 = is_valid_ptr(cam_mgr)    ? untag_ptr(read_val<uintptr_t>(pid, cam_mgr + Offsets::CAM_MGR_CAM1)) : 0;
    uintptr_t c2 = is_valid_ptr(cam_mgr)    ? untag_ptr(read_val<uintptr_t>(pid, cam_mgr + Offsets::CAM_MGR_CAM2)) : 0;
    uintptr_t c3 = is_valid_ptr(follow_cam) ? untag_ptr(read_val<uintptr_t>(pid, follow_cam + Offsets::CAM_BASE_CAM)) : 0;

    printf("[+] CamMgr=0x%lx | FollowCam=0x%lx\n", (unsigned long)cam_mgr, (unsigned long)follow_cam);
    printf("[+] Cam1(Mgr+0x20)=0x%lx | Cam2(Mgr+0x28)=0x%lx | Cam3(Follow+0x30)=0x%lx\n",
           (unsigned long)c1, (unsigned long)c2, (unsigned long)c3);

    std::vector<CamCandidate> cams;
    auto add_cam = [&](const char *label, uintptr_t cs_ptr) {
        if (!is_valid_ptr(cs_ptr)) return;
        uintptr_t nat = untag_ptr(read_val<uintptr_t>(pid, cs_ptr + 0x10));
        if (!is_valid_ptr(nat)) return;
        for (const auto &existing : cams) {
            if (existing.native_ptr == nat) return; // trung lap
        }
        cams.push_back({ label, cs_ptr, nat, std::vector<uint8_t>(0x500), std::vector<uint8_t>(0x500) });
    };

    add_cam("Cam1(Mgr+0x20)", c1);
    add_cam("Cam2(Mgr+0x28)", c2);
    add_cam("Cam3(Follow+0x30)", c3);

    if (cams.empty()) {
        printf("[-] Khong tim thay Native Camera hop le nao.\n");
        return 1;
    }

    for (auto &cam : cams) {
        printf("[+] Native %s: CS=0x%lx -> Native=0x%lx\n",
               cam.label, (unsigned long)cam.cs_ptr, (unsigned long)cam.native_ptr);
        read_mem(pid, cam.native_ptr, cam.snap1.data(), cam.snap1.size());
    }

    printf("\n>>> DUNG YEN NHAN VAT, CHI XOAY CAMERA SANG TRAI/PHAI TRONG 3 GIAY... <<<\n");
    for (int s = 3; s >= 1; --s) {
        printf("  Con %d giay...\n", s);
        fflush(stdout);
        sleep(1);
    }

    // Doc lai toa do va snapshot Camera sau khi xoay
    get_player_world_pos(pid, localPlr, my_pos);
    Vec3 my_feet = my_pos;
    Vec3 my_head = { my_pos.x, my_pos.y + 1.65f, my_pos.z };

    // Tim 1 nguoi choi gan nhat de chieu thu
    uintptr_t local_klass = untag_ptr(read_val<uintptr_t>(pid, localPlr));
    auto players = get_players(pid, matchObj, local_klass);
    bool has_near = false;
    Vec3 near_pos{};
    float near_dist = 99999.0f;
    std::string near_nick;

    for (uintptr_t p : players) {
        if (p == localPlr) continue;
        if (read_val<uint8_t>(pid, p + Offsets::PLR_IS_DEAD) != 0) continue;
        Vec3 pos{};
        if (!get_player_world_pos(pid, p, pos)) continue;
        float d = vec3_dist(my_pos, pos);
        if (d < near_dist) {
            near_dist = d;
            near_pos  = pos;
            near_nick = read_il2cpp_string(pid, read_val<uintptr_t>(pid, p + Offsets::PLR_NICKNAME));
            has_near  = true;
        }
    }

    printf("\n[*] Ket qua do ma tran View-Projection (4x4) tren man hinh %.0fx%.0f:\n", SCREEN_W, SCREEN_H);
    int total_hits = 0;

    for (auto &cam : cams) {
        if (!read_mem(pid, cam.native_ptr, cam.snap2.data(), cam.snap2.size())) continue;

        for (size_t off = 0; off + 64 <= cam.snap2.size(); off += 4) {
            float m1[16], m2[16];
            std::memcpy(m1, cam.snap1.data() + off, 64);
            std::memcpy(m2, cam.snap2.data() + off, 64);

            bool ok_vals = true;
            float diff_sum = 0.0f;
            for (int k = 0; k < 16; ++k) {
                if (!std::isfinite(m1[k]) || !std::isfinite(m2[k]) ||
                    std::fabs(m1[k]) > 100000.0f || std::fabs(m2[k]) > 100000.0f) {
                    ok_vals = false;
                    break;
                }
                diff_sum += std::fabs(m1[k] - m2[k]);
            }
            if (!ok_vals || diff_sum < 0.05f) continue;

            for (int mode = 0; mode < 2; ++mode) {
                bool col_major = (mode == 0);
                float f_sx, f_sy, f_w;
                float h_sx, h_sy, h_w;
                if (!project_point(m2, col_major, my_feet, f_sx, f_sy, f_w)) continue;
                if (!project_point(m2, col_major, my_head, h_sx, h_sy, h_w)) continue;

                // Loai bo ma tran View thuan (w luon ~1.0) va cac ma tran khong phai VP
                if (f_w < 1.2f || f_w > 18.0f || h_w < 1.2f || h_w > 18.0f) continue;

                // Nhan vat o goc nhin thu 3 luon nam gan vung giua man hinh
                if (f_sx < 150.0f || f_sx > SCREEN_W - 150.0f) continue;
                if (f_sy < 0.0f || f_sy > SCREEN_H + 80.0f) continue;

                float dy = f_sy - h_sy;
                if (std::fabs(dy) < 30.0f || std::fabs(dy) > 550.0f) continue;

                const char *layout_str = col_major ? "ColMajor" : "RowMajor";
                const char *yaxis_str  = (dy > 0.0f) ? "Y-Chuan" : "Y-Dao(Vulkan)";
                printf("  [HIT] %s + 0x%03zx | %s | %s | w=%.2f | ME_Feet(%.0f,%.0f) Head(%.0f,%.0f)\n",
                       cam.label, off, layout_str, yaxis_str, f_w, f_sx, f_sy, h_sx, h_sy);

                if (has_near) {
                    float nsx, nsy, nw;
                    bool vis = project_point(m2, col_major, { near_pos.x, near_pos.y + 1.0f, near_pos.z }, nsx, nsy, nw);
                    printf("        -> Muc tieu gan nhat '%s' (%.1fm): %s (%.0f, %.0f) w=%.2f\n",
                           near_nick.c_str(), near_dist, vis ? "TRUOC MAT" : "SAU LUNG", nsx, nsy, nw);
                }
                ++total_hits;
            }
        }
    }

    if (total_hits == 0) {
        printf("[-] Khong loc ra ma tran VP nao. Hay dam bao ban da xoay camera trong luc dem nguoc.\n");
    }
    return 0;
}
