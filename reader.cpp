// ============================================================================
//  ff_reader v2  --  doc memory Free Fire (root), day toa do qua UDP
//  Khac ban cu:
//    - KHONG con phu thuoc GOT offset: tu quet Il2CppClass theo ten trong RAM
//    - --diag / --scan / --fields / --inspect : tu tim lai offset sau moi update
//    - --auto : tu cho game, game tat thi ve trang thai cho (khong exit)
//    - Gui heartbeat moi tick (ke ca khi khong co target) de Android biet no song
//
//  Build (NDK r25+):
//    aarch64-linux-android21-clang++ -O2 -static reader2.cpp -o ff_reader
//    (neu -static loi: bo -static, them -static-libstdc++)
//
//  Push:
//    adb push ff_reader /data/local/tmp/ff_reader
//    adb shell chmod 755 /data/local/tmp/ff_reader
//
//  Dung:
//    su -c '/data/local/tmp/ff_reader --diag'            # kiem tra chain
//    su -c '/data/local/tmp/ff_reader --scan'            # tim class theo ten
//    su -c '/data/local/tmp/ff_reader --fields Match'    # in field + offset
//    su -c '/data/local/tmp/ff_reader --inspect 0x7abc'  # xem class cua 1 con tro
//    su -c '/data/local/tmp/ff_reader --auto'            # che do chay that
// ============================================================================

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

// ============================================================================
//  Cau hinh
// ============================================================================
struct Config {
    int      screen_w  = 1520;
    int      screen_h  = 720;
    int      tick_ms   = 40;      // 25 fps la du, 33ms = 30fps
    size_t   max_send  = 8;
    float    max_dist  = 150.0f;
    float    head_h    = 1.65f;
    bool     team_filter = true;
    const char *pkg   = "com.dts.freefireth";
    bool     auto_mode = false;
    bool     deep_scan = false;   // --deep: quet ca vung lon (cham hon, nhung chac hon)
};
static Config g;

// ============================================================================
//  Offset du phong (ban cu). Van giu lam fallback khi scan that bai.
//  => Moi khi FF update: chay --diag, neu dong [scan] OK thi khong can sua gi.
// ============================================================================
namespace O {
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

    // Il2CppClass
    constexpr uintptr_t KLASS_IMAGE       = 0x00;
    constexpr uintptr_t KLASS_NAME        = 0x10;
    constexpr uintptr_t KLASS_NAMESPACE   = 0x18;
    constexpr uintptr_t KLASS_STATIC      = 0xB8;
}

constexpr float    CENTER_W  = 760.0f;   // se tinh lai theo screen_w/2
constexpr uint16_t UDP_PORT  = 27015;

struct Vec2 { float x, y; };
struct Vec3 { float x, y, z; };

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
    int   is_bot;
};

struct MapRange {
    uintptr_t   start;
    uintptr_t   end;
    uintptr_t   offset;
    int         prot;    // bit0 = r, bit1 = w, bit2 = x
    std::string path;
};

static volatile sig_atomic_t g_running = 1;
static void handle_sigint(int) { g_running = 0; }

// ============================================================================
//  Doc memory
// ============================================================================
static uintptr_t untag_ptr(uintptr_t addr) { return addr & 0x00FFFFFFFFFFFFFFULL; }

static bool is_valid_ptr(uintptr_t addr) {
    uintptr_t p = untag_ptr(addr);
    return p >= 0x10000000ULL && (p & 0x7ULL) == 0;
}

static bool read_mem(pid_t pid, uintptr_t addr, void *buf, size_t size) {
    uintptr_t clean = untag_ptr(addr);
    if (clean < 0x10000 || !buf || size == 0) return false;
    struct iovec local  = { buf, size };
    struct iovec remote = { reinterpret_cast<void *>(clean), size };
    return process_vm_readv(pid, &local, 1, &remote, 1, 0) == static_cast<ssize_t>(size);
}

template <typename T>
static T read_val(pid_t pid, uintptr_t addr) {
    T val{};
    read_mem(pid, addr, &val, sizeof(T));
    return val;
}

// Doc chuoi C that (toan ky tu in duoc + co NUL). Dung de xac thuc ten class/field.
static bool read_cstr(pid_t pid, uintptr_t addr, char *out, size_t maxlen) {
    if (!out || maxlen < 4) return false;
    char tmp[160];
    size_t want = std::min(maxlen - 1, sizeof(tmp) - 1);
    if (!read_mem(pid, addr, tmp, want)) {
        want = 24;
        if (!read_mem(pid, addr, tmp, want)) return false;
    }
    size_t i = 0;
    for (; i < want; ++i) {
        unsigned char c = static_cast<unsigned char>(tmp[i]);
        if (c == 0) break;
        if (c < 0x20 || c > 0x7e) return false;
    }
    if (i == 0 || i >= want) return false;
    memcpy(out, tmp, i);
    out[i] = '\0';
    return true;
}

// ============================================================================
//  maps / process
// ============================================================================
static std::string maps_path(const std::string &line) {
    size_t p = 0;
    for (int i = 0; i < 5; ++i) {
        p = line.find(' ', p);
        if (p == std::string::npos) return std::string();
        ++p;
    }
    while (p < line.size() && line[p] == ' ') ++p;
    return line.substr(p);
}

static bool parse_maps(pid_t pid, std::vector<MapRange> &out, const char *filter) {
    char path[64];
    snprintf(path, sizeof(path), "/proc/%d/maps", pid);
    std::ifstream f(path);
    if (!f) return false;
    std::string line;
    while (std::getline(f, line)) {
        if (filter && line.find(filter) == std::string::npos) continue;
        unsigned long s = 0, e = 0, off = 0;
        char perms[8] = {0};
        if (sscanf(line.c_str(), "%lx-%lx %7s %lx", &s, &e, perms, &off) != 4) continue;
        MapRange r;
        r.start  = static_cast<uintptr_t>(s);
        r.end    = static_cast<uintptr_t>(e);
        r.offset = static_cast<uintptr_t>(off);
        r.prot   = (perms[0] == 'r' ? 1 : 0) | (perms[1] == 'w' ? 2 : 0) | (perms[2] == 'x' ? 4 : 0);
        r.path   = maps_path(line);
        out.push_back(r);
    }
    return !out.empty();
}

static bool pkg_match(const std::string &cmd, const char *pkg) {
    size_t n = strlen(pkg);
    if (cmd.size() < n) return false;
    if (cmd.compare(0, n, pkg) != 0) return false;
    return cmd.size() == n || cmd[n] == ':';
}

static pid_t find_pid(const char *pkg) {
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
        if (std::getline(f, cmd, '\0') && pkg_match(cmd, pkg)) {
            closedir(dir);
            return static_cast<pid_t>(id);
        }
    }
    closedir(dir);
    return -1;
}

static uintptr_t find_base(const std::vector<MapRange> &rs) {
    uintptr_t best = 0;
    for (const auto &r : rs) {
        if (r.offset != 0) continue;
        if (best == 0 || r.start < best) best = r.start;
    }
    if (best == 0 && !rs.empty()) best = rs[0].start;
    return best;
}

// ============================================================================
//  Quet class / field trong RAM (thay cho GOT hardcode)
// ============================================================================
// ---- tim dia chi chuoi: 3 tang, tang 1 nhanh nhat ----
static void scan_strings_in(pid_t pid, const std::vector<MapRange> &rs, const char *needle,
                            std::vector<uintptr_t> &out, size_t max_hits, int stage) {
    const size_t nlen = strlen(needle);
    if (nlen == 0 || nlen > 96) return;
    const size_t CHUNK = 256 * 1024;
    std::vector<char> buf(CHUNK);

    for (const auto &r : rs) {
        if (!(r.prot & 1)) continue;
        const bool in_mod = (r.path.find("libil2cpp.so") != std::string::npos);
        const size_t rsize = static_cast<size_t>(r.end - r.start);

        if (stage == 1 && !in_mod) continue;
        if (stage == 2) {
            if (in_mod) continue;
            if (rsize > (128u << 20)) continue;
        }
        if (stage == 3) {
            if (in_mod) continue;
            if (rsize <= (128u << 20)) continue;      // tang 2 quet roi
        }

        uintptr_t a = r.start;
        while (a < r.end && out.size() < max_hits) {
            size_t n = static_cast<size_t>(std::min<uintptr_t>(CHUNK, r.end - a));
            if (read_mem(pid, a, buf.data(), n) && n >= nlen) {
                size_t lim = n - nlen + 1;
                for (size_t i = 0; i < lim; ++i) {
                    if (buf[i] != needle[0]) continue;
                    if (memcmp(buf.data() + i, needle, nlen) != 0) continue;
                    uintptr_t hit = a + i;
                    char after = 0;
                    if (i + nlen < n) after = buf[i + nlen];
                    else if (!read_mem(pid, hit + nlen, &after, 1)) continue;
                    if (after != '\0') continue;                   // phai het chuoi
                    if (i > 0 && buf[i - 1] != '\0') continue;     // va bat dau chuoi
                    out.push_back(hit);
                    if (out.size() >= max_hits) break;
                }
            }
            a += n;
        }
        if (out.size() >= max_hits) break;
    }
}

static void find_cstr_addrs(pid_t pid, const std::vector<MapRange> &rs, const char *needle,
                            std::vector<uintptr_t> &out, size_t max_hits, bool deep) {
    out.clear();
    scan_strings_in(pid, rs, needle, out, max_hits, 1);
    if (out.empty()) scan_strings_in(pid, rs, needle, out, max_hits, 2);
    if (out.empty() && deep) scan_strings_in(pid, rs, needle, out, max_hits, 3);
}

// Tim moi o nho (vung ghi duoc) dang chua 1 trong cac gia tri trong 'targets'.
// Il2CppClass.name nam o +0x10 => klass = dia chi o nho - 0x10
static void scan_ptr_hits(pid_t pid, const std::vector<MapRange> &rs,
                          const std::vector<uintptr_t> &targets,
                          std::vector<uintptr_t> &hits, size_t max_hits) {
    const size_t CHUNK = 512 * 1024;
    std::vector<char> buf(CHUNK);

    for (const auto &r : rs) {
        if (!(r.prot & 2)) continue;
        if (r.prot & 4) continue;
        uintptr_t a = r.start;
        while (a < r.end) {
            size_t n = static_cast<size_t>(std::min<uintptr_t>(CHUNK, r.end - a));
            bool ok = read_mem(pid, a, buf.data(), n);
            if (!ok) {                                  // vung co lo -> doc trang nho
                n = 4096;
                ok = read_mem(pid, a, buf.data(), n);
            }
            if (ok) {
                size_t words = n / 8;
                for (size_t i = 0; i < words; ++i) {
                    uintptr_t w = 0;
                    memcpy(&w, buf.data() + i * 8, 8);
                    if (w < 0x10000000ULL) continue;
                    bool hit = false;
                    for (uintptr_t t : targets) if (w == t) { hit = true; break; }
                    if (!hit) continue;
                    uintptr_t at = a + i * 8;
                    if (at < 0x10) continue;
                    hits.push_back(at - 0x10);
                    if (hits.size() >= max_hits) return;
                }
            }
            a += n;
        }
    }
}

// Tim Il2CppClass* theo ten class. Khong phu thuoc bat ky offset nao cua ban build.
static uintptr_t find_klass(pid_t pid, const std::vector<MapRange> &rs, const char *cls_name, bool verbose) {
    std::vector<uintptr_t> strs;
    find_cstr_addrs(pid, rs, cls_name, strs, 8, g.deep_scan);
    if (verbose) printf("[*] '%s': %zu dia chi chuoi ten%s\n", cls_name, strs.size(),
                        strs.empty() ? " (thu --deep neu ten bi an)" : "");
    if (strs.empty()) return 0;

    std::vector<uintptr_t> cand;
    scan_ptr_hits(pid, rs, strs, cand, 32);
    if (verbose) printf("[*] '%s': %zu ung vien klass\n", cls_name, cand.size());

    for (uintptr_t k : cand) {
        if (!is_valid_ptr(k)) continue;
        uintptr_t nm  = read_val<uintptr_t>(pid, k + O::KLASS_NAME);
        uintptr_t img = read_val<uintptr_t>(pid, k + O::KLASS_IMAGE);
        if (!is_valid_ptr(img)) continue;
        char got[96];
        if (!read_cstr(pid, nm, got, sizeof(got))) continue;
        if (strcmp(got, cls_name) != 0) continue;
        return k;
    }
    return 0;
}

static bool klass_name(pid_t pid, uintptr_t klass, char *out, size_t n) {
    uintptr_t p = read_val<uintptr_t>(pid, klass + O::KLASS_NAME);
    return is_valid_ptr(p) && read_cstr(pid, p, out, n);
}

struct FieldRow {
    char    name[80];
    int32_t offset;
};

// Il2CppClass->fields: vi tri field-array doi theo ban Unity (0x78 / 0x80 / 0x88 / 0x90).
// Thu lan luot va tu kiem chung (ten doc duoc + parent hop le + offset hop ly).
static bool collect_fields(pid_t pid, uintptr_t klass, std::vector<FieldRow> &rows) {
    static const uintptr_t cands[] = {0x80, 0x78, 0x88, 0x90, 0x70};
    rows.clear();
    for (uintptr_t c : cands) {
        uintptr_t arr = read_val<uintptr_t>(pid, klass + c);
        if (!is_valid_ptr(arr)) continue;
        std::vector<FieldRow> tmp;
        for (int i = 0; i < 400; ++i) {
            uint8_t e[0x20];
            if (!read_mem(pid, arr + static_cast<uintptr_t>(i) * 0x20, e, sizeof(e))) break;
            uintptr_t np = 0, tp = 0, pp = 0;
            int32_t off = 0;
            memcpy(&np, e + 0x00, 8);
            memcpy(&tp, e + 0x08, 8);
            memcpy(&pp, e + 0x10, 8);
            memcpy(&off, e + 0x18, 4);
            if (!is_valid_ptr(np) || !is_valid_ptr(tp) || !is_valid_ptr(pp)) break;
            if (off < -1 || off > 0x8000) break;
            char nm[80];
            if (!read_cstr(pid, np, nm, sizeof(nm))) break;
            FieldRow r;
            snprintf(r.name, sizeof(r.name), "%s", nm);
            r.offset = off;
            tmp.push_back(r);
        }
        if (tmp.size() >= 3) { rows.swap(tmp); return true; }
    }
    return false;
}

static void print_fields(pid_t pid, uintptr_t klass, const char *title) {
    char nm[96] = "?";
    klass_name(pid, klass, nm, sizeof(nm));
    printf("\n=== %s : class '%s' @ 0x%lx ===\n", title, nm, (unsigned long)klass);
    uintptr_t st = read_val<uintptr_t>(pid, klass + O::KLASS_STATIC);
    printf("static_fields = 0x%lx%s\n", (unsigned long)st, is_valid_ptr(st) ? "" : "  (null)");

    std::vector<FieldRow> rows;
    if (!collect_fields(pid, klass, rows)) {
        printf("[-] Khong doc duoc mang field (layout Unity khac?) - dung Il2CppDumper.\n");
        return;
    }
    for (const auto &r : rows) {
        printf("  +0x%03X  %s\n", static_cast<unsigned>(r.offset), r.name);
    }
    printf("--- %zu field ---\n", rows.size());
}

// ============================================================================
//  Unity transform (giu nguyen logic ban cu)
// ============================================================================
static float vec3_dist(const Vec3 &a, const Vec3 &b) {
    float dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
    return std::sqrt(dx * dx + dy * dy + dz * dz);
}

static bool get_component_world_pos(pid_t pid, uintptr_t comp_ptr, Vec3 &out) {
    uintptr_t cached = untag_ptr(read_val<uintptr_t>(pid, comp_ptr + O::PLR_CACHED_PTR));
    if (!is_valid_ptr(cached)) return false;

    uintptr_t go  = untag_ptr(read_val<uintptr_t>(pid, cached + O::UNITY_GO));
    if (!is_valid_ptr(go)) return false;
    uintptr_t arr = untag_ptr(read_val<uintptr_t>(pid, go + O::UNITY_COMP_ARR));
    if (!is_valid_ptr(arr)) return false;
    uintptr_t tf  = untag_ptr(read_val<uintptr_t>(pid, arr + 0x08));
    if (!is_valid_ptr(tf)) return false;

    uintptr_t hierarchy = untag_ptr(read_val<uintptr_t>(pid, tf + O::UNITY_TF_ACCESS));
    int32_t idx         = read_val<int32_t>(pid, tf + O::UNITY_TF_ACCESS + 8);
    if (!is_valid_ptr(hierarchy) || idx < 0 || idx > 4096) return false;

    uintptr_t trs_arr = untag_ptr(read_val<uintptr_t>(pid, hierarchy + O::UNITY_HIER_TRS));
    uintptr_t par_arr = untag_ptr(read_val<uintptr_t>(pid, hierarchy + O::UNITY_HIER_TRS + 8));
    if (!is_valid_ptr(trs_arr) || untag_ptr(par_arr) < 0x10000000ULL) return false;

    TransformTRS cur{};
    if (!read_mem(pid, trs_arr + static_cast<uintptr_t>(idx) * sizeof(TransformTRS), &cur, sizeof(cur)))
        return false;
    Vec3 res = { cur.px, cur.py, cur.pz };

    int32_t parent = read_val<int32_t>(pid, par_arr + static_cast<uintptr_t>(idx) * sizeof(int32_t));
    int guard = 0;
    while (parent >= 0 && parent < 4096 && guard++ < 32) {
        TransformTRS p{};
        if (!read_mem(pid, trs_arr + static_cast<uintptr_t>(parent) * sizeof(TransformTRS), &p, sizeof(p)))
            break;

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

static void get_players(pid_t pid, uintptr_t matchObj, uintptr_t local_klass,
                        std::vector<uintptr_t> &out) {
    out.clear();
    uintptr_t dict = read_val<uintptr_t>(pid, matchObj + O::PLAYER_DICT);
    if (!is_valid_ptr(dict)) return;

    uintptr_t entries = read_val<uintptr_t>(pid, dict + 0x18);
    int32_t count     = read_val<int32_t>(pid, dict + 0x20);
    if (!is_valid_ptr(entries) || count <= 0 || count > 250) return;

    int32_t max_len = read_val<int32_t>(pid, entries + 0x18);
    if (max_len > 0 && count > max_len) count = max_len;

    std::vector<DictEntry24> buf(static_cast<size_t>(count));
    if (!read_mem(pid, entries + 0x20, buf.data(), buf.size() * sizeof(DictEntry24))) return;

    for (const auto &e : buf) {
        if (e.hashCode < 0) continue;
        uintptr_t p = untag_ptr(e.value);
        if (!is_valid_ptr(p)) continue;
        if (untag_ptr(read_val<uintptr_t>(pid, p)) != local_klass) continue;
        out.push_back(p);
    }
}

static bool read_camera_vp(pid_t pid, uintptr_t matchGame, float vp[16], uintptr_t *out_cam_cs = nullptr) {
    uintptr_t cam_mgr = untag_ptr(read_val<uintptr_t>(pid, matchGame + O::CAM_MGR));
    if (!is_valid_ptr(cam_mgr)) return false;
    uintptr_t cam_cs = untag_ptr(read_val<uintptr_t>(pid, cam_mgr + O::CAM_MGR_MAIN));
    if (!is_valid_ptr(cam_cs)) return false;
    if (out_cam_cs) *out_cam_cs = cam_cs;
    uintptr_t cam_nat = untag_ptr(read_val<uintptr_t>(pid, cam_cs + O::CAM_NATIVE_PTR));
    if (!is_valid_ptr(cam_nat)) return false;
    return read_mem(pid, cam_nat + O::CAM_VP_MATRIX, vp, sizeof(float) * 16);
}

static bool world_to_screen(const float m[16], const Vec3 &p, Vec2 &out, float *out_w = nullptr) {
    float x = p.x * m[0] + p.y * m[4] + p.z * m[8]  + m[12];
    float y = p.x * m[1] + p.y * m[5] + p.z * m[9]  + m[13];
    float w = p.x * m[3] + p.y * m[7] + p.z * m[11] + m[15];
    if (!std::isfinite(x) || !std::isfinite(y) || !std::isfinite(w) || w <= 0.35f) return false;
    if (out_w) *out_w = w;
    const float cx = g.screen_w * 0.5f;
    const float cy = g.screen_h * 0.5f;
    out.x = cx * (1.0f + x / w);
    out.y = cy * (1.0f - y / w);
    return std::isfinite(out.x) && std::isfinite(out.y);
}

// ============================================================================
//  Tim statics: uu tien quet class theo ten, fallback GOT
// ============================================================================
static uintptr_t resolve_statics(pid_t pid, uintptr_t base,
                                 const std::vector<MapRange> &mods, bool verbose) {
    uintptr_t klass = find_klass(pid, mods, "GameFacade", verbose);
    if (klass) {
        uintptr_t st = read_val<uintptr_t>(pid, klass + O::KLASS_STATIC);
        if (is_valid_ptr(st)) {
            if (verbose)
                printf("[+] statics qua scan: GameFacade klass=0x%lx statics=0x%lx\n",
                       (unsigned long)klass, (unsigned long)st);
            return st;
        }
        if (verbose) printf("[!] GameFacade tim thay nhung static_fields = 0, thu GOT\n");
    }

    uintptr_t slot = read_val<uintptr_t>(pid, base + O::GAMEFACADE_GOT);
    uintptr_t cls  = is_valid_ptr(slot) ? read_val<uintptr_t>(pid, slot) : 0;
    uintptr_t st   = is_valid_ptr(cls) ? read_val<uintptr_t>(pid, cls + O::STATIC_FIELDS) : 0;
    if (!is_valid_ptr(st) && is_valid_ptr(slot)) st = read_val<uintptr_t>(pid, slot + O::STATIC_FIELDS);
    if (verbose)
        printf("[GOT] rva=0x%lx slot=0x%lx klass=0x%lx statics=0x%lx\n",
               (unsigned long)O::GAMEFACADE_GOT, (unsigned long)slot,
               (unsigned long)cls, (unsigned long)st);
    return is_valid_ptr(st) ? st : 0;
}

// ============================================================================
//  DIAG
// ============================================================================
static void kv(const char *label, unsigned long off, uintptr_t val, const char *note = "") {
    printf("  %-18s +0x%-4lx = 0x%-12lx %s\n", label, off, (unsigned long)val, note);
}

static int do_diag(pid_t pid, uintptr_t base, const std::vector<MapRange> &mods) {
    printf("========== DIAG ==========\n");
    printf("pid            = %d\n", pid);
    printf("libil2cpp base = 0x%lx\n", (unsigned long)base);
    printf("screen         = %dx%d\n", g.screen_w, g.screen_h);

    uint32_t magic = read_val<uint32_t>(pid, base);
    printf("ELF magic      = 0x%08x %s\n", magic, magic == 0x464C457F ? "(OK)" : "(SAI -> base sai)");
    if (magic != 0x464C457F) return 2;

    size_t ro = 0, rw = 0;
    for (const auto &r : mods) { if (r.prot & 1) ++ro; if (r.prot & 2) ++rw; }
    printf("so mapping     = %zu vung doc, %zu vung ghi\n\n", ro, rw);

    uintptr_t statics = resolve_statics(pid, base, mods, true);
    if (!statics) { printf("[-] KHONG tim duoc statics -> chet ngay buoc 1\n"); return 2; }
    printf("\n[1] statics = 0x%lx\n", (unsigned long)statics);

    uintptr_t matchGame = untag_ptr(read_val<uintptr_t>(pid, statics + O::CUR_MATCH_GAME));
    kv("matchGame", O::CUR_MATCH_GAME, matchGame, is_valid_ptr(matchGame) ? "" : "<-- NULL (offset CUR_MATCH_GAME sai hoac dang o lobby)");
    if (!is_valid_ptr(matchGame)) { printf("\n=> Hay vao 1 tran roi chay lai. Neu trong tran ma van NULL: chay --fields GameFacade de tim offset moi.\n"); return 2; }

    uintptr_t matchObj = untag_ptr(read_val<uintptr_t>(pid, matchGame + O::M_MATCH));
    kv("matchObj", O::M_MATCH, matchObj, is_valid_ptr(matchObj) ? "" : "<-- NULL (M_MATCH sai)");

    uintptr_t camMgr = untag_ptr(read_val<uintptr_t>(pid, matchGame + O::CAM_MGR));
    kv("camMgr", O::CAM_MGR, camMgr);

    uintptr_t localPlr = is_valid_ptr(matchObj)
        ? untag_ptr(read_val<uintptr_t>(pid, matchObj + O::LOCAL_PLAYER)) : 0;
    kv("localPlayer", O::LOCAL_PLAYER, localPlr, is_valid_ptr(localPlr) ? "" : "<-- NULL (LOCAL_PLAYER sai / dang spectate)");

    uintptr_t dict = is_valid_ptr(matchObj)
        ? untag_ptr(read_val<uintptr_t>(pid, matchObj + O::PLAYER_DICT)) : 0;
    kv("playerDict", O::PLAYER_DICT, dict);

    int32_t dictCount = 0;
    if (is_valid_ptr(dict)) dictCount = read_val<int32_t>(pid, dict + 0x20);
    printf("  dict.count         = %d\n", dictCount);

    float vp[16]{};
    uintptr_t camCs = 0;
    bool cam_ok = is_valid_ptr(matchGame) && read_camera_vp(pid, matchGame, vp, &camCs);
    printf("  camera VP          = %s (camCs=0x%lx)\n", cam_ok ? "OK" : "FAIL", (unsigned long)camCs);
    if (cam_ok) {
        printf("  vp[12..15]         = %.3f %.3f %.3f %.3f\n", vp[12], vp[13], vp[14], vp[15]);
        bool sane = std::isfinite(vp[0]) && std::isfinite(vp[5]) && std::fabs(vp[15]) > 0.0001f;
        printf("  vp sanity          = %s\n", sane ? "OK" : "RAC (CAM_VP_MATRIX sai)");
    }

    uintptr_t klass_local = is_valid_ptr(localPlr) ? untag_ptr(read_val<uintptr_t>(pid, localPlr)) : 0;
    printf("\n[2] localPlayer klass = 0x%lx ", (unsigned long)klass_local);
    char kn[96];
    if (is_valid_ptr(klass_local) && klass_name(pid, klass_local, kn, sizeof(kn))) printf("('%s')\n", kn);
    else printf("(khong doc duoc ten)\n");

    if (is_valid_ptr(localPlr)) {
        printf("  isDead             = %d\n", read_val<uint8_t>(pid, localPlr + O::PLR_IS_DEAD));
        printf("  teamIndex          = %d\n", read_val<int32_t>(pid, localPlr + O::PLR_TEAM_INDEX));
        Vec3 pos{};
        bool ok = get_component_world_pos(pid, localPlr, pos);
        printf("  worldPos           = %s (%.2f, %.2f, %.2f)\n", ok ? "OK" : "FAIL", pos.x, pos.y, pos.z);
    }

    std::vector<uintptr_t> players;
    if (is_valid_ptr(matchObj) && is_valid_ptr(klass_local)) {
        get_players(pid, matchObj, klass_local, players);
    }
    printf("\n[3] players tim duoc = %zu\n", players.size());
    int shown = 0;
    for (uintptr_t p : players) {
        if (shown++ >= 6) break;
        Vec3 pos{};
        bool ok = get_component_world_pos(pid, p, pos);
        printf("   p=0x%-12lx dead=%d team=%-3d bot=%d pos=%s(%.1f,%.1f,%.1f)\n",
               (unsigned long)p,
               read_val<uint8_t>(pid, p + O::PLR_IS_DEAD),
               read_val<int32_t>(pid, p + O::PLR_TEAM_INDEX),
               read_val<uint8_t>(pid, p + O::PLR_IS_BOT),
               ok ? "" : "FAIL", pos.x, pos.y, pos.z);
    }

    printf("\n[4] ket luan nhanh\n");
    if (!is_valid_ptr(matchObj))       printf("   -> M_MATCH (0x90) hoac class layout doi. Chay: --fields <ten class cua matchGame>\n");
    else if (!is_valid_ptr(localPlr))  printf("   -> LOCAL_PLAYER (0xD8) sai\n");
    else if (!is_valid_ptr(dict))      printf("   -> PLAYER_DICT (0x148) sai\n");
    else if (dictCount <= 0)           printf("   -> dict rong: PLAYER_DICT tro sai cho\n");
    else if (players.empty())          printf("   -> loc theo klass that bai: player klass != local klass (offset PLR_CACHED_PTR / UNITY_GO sai?)\n");
    else if (!cam_ok)                  printf("   -> camera chain sai (CAM_MGR / CAM_MGR_MAIN / CAM_NATIVE_PTR / CAM_VP_MATRIX)\n");
    else                               printf("   -> chain co ve OK. Neu overlay van trong: kiem tra UDP (--listen) / offset ve man hinh.\n");

    printf("\nMeo: --inspect 0x<addr> de xem class + field cua bat ky con tro nao o tren.\n");
    return 0;
}

// ============================================================================
//  LISTEN
// ============================================================================
static int run_udp_listener() {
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

    printf("[*] Nghe UDP 127.0.0.1:%u ...\n", UDP_PORT);
    char buf[2048];
    for (int i = 1; i <= 3; ++i) {
        ssize_t n = recvfrom(sock, buf, sizeof(buf) - 1, 0, nullptr, nullptr);
        if (n <= 0) { printf("[-] Khong nhan duoc goi tin.\n"); close(sock); return 1; }
        buf[n] = '\0';
        printf("\n--- GOI #%d (%zd bytes) ---\n%s", i, n, buf);
        usleep(150000);
    }
    close(sock);
    return 0;
}

// ============================================================================
//  Vong lap chinh
// ============================================================================
static int run_main_loop(pid_t pid, uintptr_t base, const std::vector<MapRange> &mods) {
    uintptr_t statics = resolve_statics(pid, base, mods, false);
    if (!statics) { printf("[-] Khong tim duoc statics\n"); return 1; }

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

    uint32_t tick = 0;
    int      fail_streak = 0;
    uintptr_t cached_match = 0;
    uintptr_t cached_klass = 0;
    int32_t   cached_team  = 0;

    while (g_running) {
        if (kill(pid, 0) != 0) break;

        // Tu tim lai statics neu chain chet qua lau (FF restart / doi tran lau)
        if ((tick % 250) == 0 && fail_streak > 100) {
            uintptr_t st = resolve_statics(pid, base, mods, false);
            if (st) statics = st;
        }

        uintptr_t matchGame = read_val<uintptr_t>(pid, statics + O::CUR_MATCH_GAME);
        uintptr_t matchObj  = is_valid_ptr(matchGame) ? read_val<uintptr_t>(pid, matchGame + O::M_MATCH) : 0;
        uintptr_t localPlr  = is_valid_ptr(matchObj)  ? untag_ptr(read_val<uintptr_t>(pid, matchObj + O::LOCAL_PLAYER)) : 0;

        if (matchObj != cached_match) { cached_match = matchObj; cached_klass = 0; cached_team = 0; }

        if (is_valid_ptr(localPlr)) {
            uintptr_t k = untag_ptr(read_val<uintptr_t>(pid, localPlr));
            if (is_valid_ptr(k)) cached_klass = k;
            int32_t ct = read_val<int32_t>(pid, localPlr + O::PLR_TEAM_INDEX);
            if (ct != 0) cached_team = ct;
        }

        visible.clear();
        float vp[16]{};
        uintptr_t cam_cs = 0;

        if (is_valid_ptr(matchObj) && is_valid_ptr(cached_klass) &&
            read_camera_vp(pid, matchGame, vp, &cam_cs)) {

            bool local_alive = is_valid_ptr(localPlr) &&
                               read_val<uint8_t>(pid, localPlr + O::PLR_IS_DEAD) == 0;

            Vec3 ref_pos{};
            bool has_ref = false;
            if (local_alive) has_ref = get_component_world_pos(pid, localPlr, ref_pos);
            if (!has_ref && is_valid_ptr(cam_cs)) has_ref = get_component_world_pos(pid, cam_cs, ref_pos);

            get_players(pid, matchObj, cached_klass, raw_players);

            for (uintptr_t p : raw_players) {
                if (p == localPlr) continue;
                if (read_val<uint8_t>(pid, p + O::PLR_IS_DEAD) != 0) continue;

                if (g.team_filter && cached_team != 0) {
                    if (read_val<int32_t>(pid, p + O::PLR_TEAM_INDEX) == cached_team) continue;
                }

                Vec3 feet{};
                if (!get_component_world_pos(pid, p, feet)) continue;

                float dist = 0.0f;
                if (has_ref) {
                    dist = vec3_dist(ref_pos, feet);
                    if (g.max_dist > 0 && dist > g.max_dist) continue;
                }

                Vec3 head = { feet.x, feet.y + g.head_h, feet.z };
                Vec2 f2{}, h2{};
                float w_depth = 0.0f;
                if (!world_to_screen(vp, feet, f2, &w_depth)) continue;
                if (!world_to_screen(vp, head, h2)) continue;

                if (!has_ref) {
                    dist = w_depth;
                    if (g.max_dist > 0 && dist > g.max_dist) continue;
                }

                float box_h = f2.y - h2.y;
                if (box_h < 6.0f || box_h > g.screen_h * 1.4f) continue;
                if (h2.x < -60.0f || h2.x > g.screen_w + 60.0f) continue;
                if (f2.y < -60.0f || h2.y > g.screen_h + 60.0f) continue;

                OverlayTarget t{};
                t.head_x = h2.x;
                t.head_y = h2.y;
                t.feet_y = f2.y;
                t.dist   = dist;
                t.is_bot = read_val<uint8_t>(pid, p + O::PLR_IS_BOT) != 0 ? 1 : 0;
                visible.push_back(t);
            }

            if (visible.size() > 1) {
                std::sort(visible.begin(), visible.end(),
                          [](const OverlayTarget &a, const OverlayTarget &b) { return a.dist < b.dist; });
            }
            fail_streak = 0;
        } else {
            if (fail_streak < 10000) ++fail_streak;
        }

        size_t send_n = std::min(visible.size(), g.max_send);
        int len = snprintf(packet, sizeof(packet), "F,%d,%d,%zu\n", g.screen_w, g.screen_h, send_n);
        for (size_t i = 0; i < send_n; ++i) {
            const auto &t = visible[i];
            if (len >= static_cast<int>(sizeof(packet)) - 64) break;
            len += snprintf(packet + len, sizeof(packet) - static_cast<size_t>(len),
                            "T,%.0f,%.0f,%.0f,%.0f,%d\n",
                            t.head_x, t.head_y, t.feet_y, t.dist, t.is_bot);
        }
        sendto(sock, packet, static_cast<size_t>(len), 0,
               reinterpret_cast<struct sockaddr *>(&dst), sizeof(dst));

        usleep(static_cast<useconds_t>(g.tick_ms) * 1000);
        (void)tick;
        ++tick;
    }

    close(sock);
    return 0;
}

// ============================================================================
//  main
// ============================================================================
static void usage() {
    printf("ff_reader v2\n");
    printf("  --diag              kiem tra toan bo chain (chay trong tran)\n");
    printf("  --scan [Ten,..]     tim Il2CppClass theo ten\n");
    printf("  --fields <Ten>      in field + offset cua class\n");
    printf("  --inspect 0x<addr>  xem class + field cua 1 con tro\n");
    printf("  --listen            nghe UDP (kiem tra reader co day du lieu)\n");
    printf("  --auto              chay lien tuc, tu cho game\n");
    printf("  --pkg <ten>         package game (mac dinh com.dts.freefireth)\n");
    printf("  --w / --h <px>      do phan giai game (mac dinh 1520x720)\n");
    printf("  --tick <ms>         chu ky (mac dinh 40)\n");
    printf("  --max <n>           so target toi da gui di (mac dinh 8)\n");
    printf("  --head <m>          chieu cao dau (mac dinh 1.65)\n");
    printf("  --no-team           tat loc dong doi\n");
}

int main(int argc, char **argv) {
    const char *fields_arg  = nullptr;
    const char *inspect_arg = nullptr;
    const char *scan_arg    = nullptr;
    bool diag = false, listen = false;

    for (int i = 1; i < argc; ++i) {
        const char *a = argv[i];
        if (!strcmp(a, "--diag")) diag = true;
        else if (!strcmp(a, "--listen")) listen = true;
        else if (!strcmp(a, "--auto")) g.auto_mode = true;
        else if (!strcmp(a, "--no-team")) g.team_filter = false;
        else if (!strcmp(a, "--deep")) g.deep_scan = true;
        else if (!strcmp(a, "--fields") && i + 1 < argc) fields_arg = argv[++i];
        else if (!strcmp(a, "--inspect") && i + 1 < argc) inspect_arg = argv[++i];
        else if (!strcmp(a, "--pkg") && i + 1 < argc) g.pkg = argv[++i];
        else if (!strcmp(a, "--w") && i + 1 < argc) g.screen_w = atoi(argv[++i]);
        else if (!strcmp(a, "--h") && i + 1 < argc) g.screen_h = atoi(argv[++i]);
        else if (!strcmp(a, "--tick") && i + 1 < argc) g.tick_ms = atoi(argv[++i]);
        else if (!strcmp(a, "--max") && i + 1 < argc) g.max_send = (size_t)atoi(argv[++i]);
        else if (!strcmp(a, "--head") && i + 1 < argc) g.head_h = (float)atof(argv[++i]);
        else if (!strcmp(a, "--scan")) {
            if (i + 1 < argc && argv[i + 1][0] != '-') scan_arg = argv[++i];
            else scan_arg = "";
        } else if (!strcmp(a, "-h") || !strcmp(a, "--help")) { usage(); return 0; }
        else { printf("Tham so la: %s\n", a); usage(); return 1; }
    }
    if (g.tick_ms < 16) g.tick_ms = 16;

    signal(SIGINT, handle_sigint);
    signal(SIGTERM, handle_sigint);

    if (listen) return run_udp_listener();

    for (;;) {
        pid_t pid = find_pid(g.pkg);
        while (pid <= 0 && g.auto_mode && g_running) {
            usleep(500000);
            pid = find_pid(g.pkg);
        }
        if (pid <= 0 || !g_running) {
            if (!g.auto_mode) printf("[-] Khong thay process '%s'\n", g.pkg);
            return 1;
        }

        std::vector<MapRange> mods;
        if (!parse_maps(pid, mods, "libil2cpp.so")) {
            printf("[-] Khong thay libil2cpp.so trong maps\n");
            if (!g.auto_mode) return 1;
            usleep(1000000);
            continue;
        }
        std::vector<MapRange> allmaps;
        parse_maps(pid, allmaps, nullptr);
        uintptr_t base = find_base(mods);
        if (!base || read_val<uint32_t>(pid, base) != 0x464C457F) {
            printf("[-] base libil2cpp khong hop le (0x%lx)\n", (unsigned long)base);
            if (!g.auto_mode) return 1;
            usleep(1000000);
            continue;
        }

        if (scan_arg) {
            const char *names = (scan_arg && *scan_arg) ? scan_arg
                : "GameFacade,MatchGame,MatchManager,CameraManager,Player,LocalPlayer";
            std::string list(names);
            size_t start = 0;
            while (start <= list.size()) {
                size_t comma = list.find(',', start);
                if (comma == std::string::npos) comma = list.size();
                std::string one = list.substr(start, comma - start);
                if (!one.empty()) {
                    uintptr_t k = find_klass(pid, allmaps, one.c_str(), true);
                    if (k) {
                        uintptr_t st = read_val<uintptr_t>(pid, k + O::KLASS_STATIC);
                        printf("  [FOUND] %-16s klass=0x%lx rva=0x%lx statics=0x%lx\n",
                               one.c_str(), (unsigned long)k,
                               (unsigned long)(k - base), (unsigned long)st);
                    } else {
                        printf("  [ --  ] %-16s khong tim thay\n", one.c_str());
                    }
                }
                start = comma + 1;
            }
            return 0;
        }

        if (fields_arg) {
            uintptr_t k = find_klass(pid, allmaps, fields_arg, true);
            if (!k) { printf("[-] Khong tim thay class '%s'\n", fields_arg); return 2; }
            print_fields(pid, k, fields_arg);
            return 0;
        }

        if (inspect_arg) {
            uintptr_t obj = (uintptr_t)strtoull(inspect_arg, nullptr, 0);
            if (!is_valid_ptr(obj)) { printf("[-] dia chi khong hop le\n"); return 2; }
            uintptr_t k = untag_ptr(read_val<uintptr_t>(pid, obj));
            if (!is_valid_ptr(k)) { printf("[-] obj->klass khong hop le\n"); return 2; }
            print_fields(pid, k, "inspect");
            return 0;
        }

        if (diag) return do_diag(pid, base, allmaps);

        int rc = run_main_loop(pid, base, allmaps);
        if (!g.auto_mode) return rc;
        usleep(2000000);   // dang o menu / chua vao tran: cho lau hon, dung quet lien tuc
    }
}
