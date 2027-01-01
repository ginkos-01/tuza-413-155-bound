// Zero-dependency C++17 exhaustive verifier for all 2,131,019 labeled graphs on n <= 7
// vertices, cross-validating Song (hexagon:2612.00916v1, Sec. 6) and verifying:
//   - Song (2026)     :  27*tau(G) +   c_Delta(G) <=   72*nu(G)
//   - v1.0.0 (Thm 1a) : 155*tau(G) + 6*c_Delta(G) <=  413*nu(G)
//   - v2.0.0 (PRIMARY): 411*tau(G) + 4*c_Delta(G) <= 1095*nu(G)  (365/137)
//
// Also evaluates deterministic connected-graph (c_Delta = 1) and block-windmill
// W_{r,1} (r copies of K_4 + one K_5 sharing a single cut-vertex) thresholds.
//
// Build: g++ -O3 -std=c++17 -Wall -Wextra -Werror exhaustive_tuza_365_137.cpp -o exhaustive_tuza
// Run  : ./exhaustive_tuza --json ../../audit/exhaustive_n7_verification.json

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

namespace {

struct DSU7 {
    std::array<uint8_t, 7> p;
    void reset(int n) {
        for (int i = 0; i < n; ++i) p[i] = static_cast<uint8_t>(i);
    }
    int find(int x) {
        while (p[x] != x) {
            p[x] = p[p[x]];
            x = p[x];
        }
        return x;
    }
    void unite(int a, int b) {
        a = find(a);
        b = find(b);
        if (a != b) p[b] = static_cast<uint8_t>(a);
    }
};

struct DSU21 {
    std::array<uint8_t, 21> p;
    void reset(int m) {
        for (int i = 0; i < m; ++i) p[i] = static_cast<uint8_t>(i);
    }
    int find(int x) {
        while (p[x] != x) {
            p[x] = p[p[x]];
            x = p[x];
        }
        return x;
    }
    void unite(int a, int b) {
        a = find(a);
        b = find(b);
        if (a != b) p[b] = static_cast<uint8_t>(a);
    }
};

struct TriInfo {
    uint32_t mask;
    uint8_t u, v, w;
    uint8_t e0, e1, e2;
};

struct LevelStats {
    int n = 0;
    uint64_t total_graphs = 0;
    uint64_t song_strict_drops = 0;
    uint64_t thm1c_3895_1461_strict_drops = 0;
    uint64_t thm1a_413_155_strict_drops = 0;
    uint64_t thm1_365_137_strict_drops = 0;
    uint64_t c_delta_gt_q = 0;
    uint64_t violations_tuza_bounds = 0;
    uint64_t violations_song = 0;
    uint64_t violations_3895_1461 = 0;
    uint64_t violations_413_155 = 0;
    uint64_t violations_365_137 = 0;
    uint64_t max_nu = 0;
};

LevelStats run_level(int n) {
    LevelStats st;
    st.n = n;

    int edge_id[7][7];
    std::array<uint8_t, 21> eu{};
    std::array<uint8_t, 21> ev{};
    int m = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            edge_id[i][j] = edge_id[j][i] = m;
            eu[m] = static_cast<uint8_t>(i);
            ev[m] = static_cast<uint8_t>(j);
            ++m;
        }
    }

    std::vector<TriInfo> tris;
    std::array<std::vector<int>, 21> edge_tris;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            for (int k = j + 1; k < n; ++k) {
                uint8_t e0 = static_cast<uint8_t>(edge_id[i][j]);
                uint8_t e1 = static_cast<uint8_t>(edge_id[i][k]);
                uint8_t e2 = static_cast<uint8_t>(edge_id[j][k]);
                uint32_t tm = (1u << e0) | (1u << e1) | (1u << e2);
                int tid = static_cast<int>(tris.size());
                tris.push_back(TriInfo{tm, static_cast<uint8_t>(i), static_cast<uint8_t>(j), static_cast<uint8_t>(k), e0, e1, e2});
                edge_tris[e0].push_back(tid);
                edge_tris[e1].push_back(tid);
                edge_tris[e2].push_back(tid);
            }
        }
    }

    const uint32_t total = (1u << m);
    st.total_graphs = total;

    std::vector<uint8_t> tau(total, 0);
    std::vector<uint8_t> nu(total, 0);

    const int num_tris = static_cast<int>(tris.size());
    DSU7 dsu_v;
    DSU21 dsu_e;

    for (uint32_t mask = 1; mask < total; ++mask) {
        int first_t = -1;
        uint32_t tri_edge_union = 0;
        uint8_t tri_vert_mask = 0;

        for (int t = 0; t < num_tris; ++t) {
            if ((mask & tris[t].mask) == tris[t].mask) {
                if (first_t == -1) first_t = t;
                tri_edge_union |= tris[t].mask;
                tri_vert_mask |= static_cast<uint8_t>((1u << tris[t].u) | (1u << tris[t].v) | (1u << tris[t].w));
            }
        }

        if (first_t == -1) {
            continue;
        }

        const TriInfo& ft = tris[first_t];
        // Exact tau(G)
        uint8_t t0 = tau[mask ^ (1u << ft.e0)];
        uint8_t t1 = tau[mask ^ (1u << ft.e1)];
        uint8_t t2 = tau[mask ^ (1u << ft.e2)];
        uint8_t tv = static_cast<uint8_t>(1 + std::min(t0, std::min(t1, t2)));
        tau[mask] = tv;

        // Exact nu(G): edge ft.e0 is either unused or covered by some triangle containing ft.e0
        uint8_t nv = nu[mask ^ (1u << ft.e0)];
        for (int tid : edge_tris[ft.e0]) {
            uint32_t tm = tris[tid].mask;
            if ((mask & tm) == tm) {
                uint8_t cand = static_cast<uint8_t>(1 + nu[mask ^ tm]);
                if (cand > nv) nv = cand;
            }
        }
        nu[mask] = nv;
        if (nv > st.max_nu) st.max_nu = nv;

        // Exact q(G): connected components of G containing at least one triangle
        dsu_v.reset(n);
        for (uint32_t em = mask; em != 0; em &= (em - 1)) {
            int e = __builtin_ctz(em);
            dsu_v.unite(eu[e], ev[e]);
        }
        uint8_t q_roots = 0;
        for (int v = 0; v < n; ++v) {
            if (tri_vert_mask & (1u << v)) {
                q_roots |= static_cast<uint8_t>(1u << dsu_v.find(v));
            }
        }
        int q = __builtin_popcount(q_roots);

        // Exact c_Delta(G): connected components of the triangle edge-intersection graph
        // Equivalently, connected components among edges in tri_edge_union where each
        // triangle in mask unites its three edges.
        dsu_e.reset(m);
        for (int t = first_t; t < num_tris; ++t) {
            if ((mask & tris[t].mask) == tris[t].mask) {
                dsu_e.unite(tris[t].e0, tris[t].e1);
                dsu_e.unite(tris[t].e0, tris[t].e2);
            }
        }
        uint32_t c_roots = 0;
        for (uint32_t em = tri_edge_union; em != 0; em &= (em - 1)) {
            int e = __builtin_ctz(em);
            c_roots |= (1u << dsu_e.find(e));
        }
        int c_delta = __builtin_popcount(c_roots);

        if (!(nv <= tv && tv <= 3 * nv && q <= c_delta && c_delta <= nv)) {
            ++st.violations_tuza_bounds;
        }
        if (c_delta > q) {
            ++st.c_delta_gt_q;
        }

        if (27 * tv + c_delta > 72 * nv) ++st.violations_song;
        if (1461 * tv + 15 * c_delta > 3895 * nv) ++st.violations_3895_1461;
        if (155 * tv + 6 * c_delta > 413 * nv) ++st.violations_413_155;
        if (411 * tv + 4 * c_delta > 1095 * nv) ++st.violations_365_137;

        const int base_8_3 = (8 * nv) / 3;
        if ((72 * nv - c_delta) / 27 < base_8_3) ++st.song_strict_drops;
        if ((3895 * nv - 15 * c_delta) / 1461 < base_8_3) ++st.thm1c_3895_1461_strict_drops;
        if ((413 * nv - 6 * c_delta) / 155 < base_8_3) ++st.thm1a_413_155_strict_drops;
        if ((1095 * nv - 4 * c_delta) / 411 < base_8_3) ++st.thm1_365_137_strict_drops;
    }

    return st;
}

struct BenchmarkCase {
    std::string label;
    int64_t nu;
    int64_t c_delta;
    int64_t q;
    int64_t floor_8_3;
    int64_t floor_song;
    int64_t floor_3895_1461;
    int64_t floor_413_155;
    int64_t floor_365_137;
};

BenchmarkCase eval_bench(const std::string& label, int64_t nu, int64_t c_delta, int64_t q) {
    return BenchmarkCase{
        label,
        nu,
        c_delta,
        q,
        (8 * nu) / 3,
        (72 * nu - c_delta) / 27,
        (3895 * nu - 15 * c_delta) / 1461,
        (413 * nu - 6 * c_delta) / 155,
        (1095 * nu - 4 * c_delta) / 411,
    };
}

}  // namespace

int main(int argc, char** argv) {
    std::string json_out;
    for (int i = 1; i + 1 < argc; ++i) {
        if (std::string(argv[i]) == "--json") {
            json_out = argv[i + 1];
        }
    }

    std::vector<LevelStats> levels;
    LevelStats totals;
    for (int n = 1; n <= 7; ++n) {
        LevelStats s = run_level(n);
        levels.push_back(s);
        totals.total_graphs += s.total_graphs;
        totals.song_strict_drops += s.song_strict_drops;
        totals.thm1c_3895_1461_strict_drops += s.thm1c_3895_1461_strict_drops;
        totals.thm1a_413_155_strict_drops += s.thm1a_413_155_strict_drops;
        totals.thm1_365_137_strict_drops += s.thm1_365_137_strict_drops;
        totals.c_delta_gt_q += s.c_delta_gt_q;
        totals.violations_tuza_bounds += s.violations_tuza_bounds;
        totals.violations_song += s.violations_song;
        totals.violations_3895_1461 += s.violations_3895_1461;
        totals.violations_413_155 += s.violations_413_155;
        totals.violations_365_137 += s.violations_365_137;
        if (s.max_nu > totals.max_nu) totals.max_nu = s.max_nu;
    }

    // Also compute grouped n=1..5 sum to compare directly with Song Table (Sec. 6)
    uint64_t n15_total = 0, n15_song = 0, n15_3895 = 0, n15_cdq = 0, n15_365 = 0, n15_413 = 0;
    for (int i = 0; i < 5; ++i) {
        n15_total += levels[i].total_graphs;
        n15_song += levels[i].song_strict_drops;
        n15_3895 += levels[i].thm1c_3895_1461_strict_drops;
        n15_cdq += levels[i].c_delta_gt_q;
        n15_365 += levels[i].thm1_365_137_strict_drops;
        n15_413 += levels[i].thm1a_413_155_strict_drops;
    }

    // Deterministic connected-graph and block-windmill benchmarks
    // W_{r,1}: r copies of K_4 (nu=1, c_Delta=1 each) + 1 copy of K_5 (nu=2, c_Delta=1) at a cut-vertex
    std::vector<BenchmarkCase> benches = {
        eval_bench("W_{9,1} (Song Rem. 4.3, n=32)", 11, 10, 1),
        eval_bench("W_{100,1} (n=305)", 102, 101, 1),
        eval_bench("W_{1000,1} (n=3005)", 1002, 1001, 1),
        eval_bench("Single cluster c_Delta=1 at nu=137", 137, 1, 1),
        eval_bench("Single cluster c_Delta=1 at nu=155", 155, 1, 1),
        eval_bench("Single cluster c_Delta=1 at nu=1000", 1000, 1, 1),
    };

    std::cout << "EXHAUSTIVE VERIFICATION n=1..7 (C++17, zero external deps)\n";
    std::cout << "  n=1..5: total=" << n15_total << " song_drops=" << n15_song
              << " 3895_drops=" << n15_3895
              << " 413_drops=" << n15_413 << " 365_drops=" << n15_365 << " c_delta>q=" << n15_cdq << "\n";
    for (int i = 5; i < 7; ++i) {
        const auto& s = levels[i];
        std::cout << "  n=" << s.n << "   : total=" << s.total_graphs
                  << " song_drops=" << s.song_strict_drops
                  << " 3895_drops=" << s.thm1c_3895_1461_strict_drops
                  << " 413_drops=" << s.thm1a_413_155_strict_drops
                  << " 365_drops=" << s.thm1_365_137_strict_drops
                  << " c_delta>q=" << s.c_delta_gt_q << "\n";
    }
    std::cout << "  TOTAL : total=" << totals.total_graphs
              << " song_drops=" << totals.song_strict_drops
              << " 3895_drops=" << totals.thm1c_3895_1461_strict_drops
              << " 413_drops=" << totals.thm1a_413_155_strict_drops
              << " 365_drops=" << totals.thm1_365_137_strict_drops
              << " c_delta>q=" << totals.c_delta_gt_q << "\n";
    std::cout << "  VIOLATIONS: tuza=" << totals.violations_tuza_bounds
              << " song=" << totals.violations_song
              << " 3895/1461=" << totals.violations_3895_1461
              << " 413/155=" << totals.violations_413_155
              << " 365/137=" << totals.violations_365_137 << "\n";
    std::cout << "\nCONNECTED & WINDMILL BENCHMARKS:\n";
    for (const auto& b : benches) {
        std::cout << "  " << std::left << std::setw(36) << b.label
                  << " nu=" << b.nu << " c_Delta=" << b.c_delta
                  << " | floor(8/3)=" << b.floor_8_3
                  << " Song=" << b.floor_song
                  << " 3895/1461=" << b.floor_3895_1461
                  << " 413/155=" << b.floor_413_155
                  << " 365/137=" << b.floor_365_137 << "\n";
    }

    // Strict cross-validation assertions against Song (hexagon:2612.00916v1, Sec. 6)
    bool ok = true;
    if (totals.total_graphs != 2131019ULL) { std::cerr << "FAIL total_graphs\n"; ok = false; }
    if (totals.song_strict_drops != 517301ULL) { std::cerr << "FAIL song_strict_drops\n"; ok = false; }
    if (totals.c_delta_gt_q != 269995ULL) { std::cerr << "FAIL c_delta_gt_q\n"; ok = false; }
    if (totals.violations_tuza_bounds != 0 || totals.violations_song != 0 ||
        totals.violations_3895_1461 != 0 ||
        totals.violations_413_155 != 0 || totals.violations_365_137 != 0) {
        std::cerr << "FAIL violations != 0\n"; ok = false;
    }

    if (!json_out.empty()) {
        std::ofstream f(json_out);
        if (!f) {
            std::cerr << "Failed to open output JSON: " << json_out << "\n";
            return 2;
        }
        f << "{\n";
        f << "  \"status\": \"" << (ok ? "VERIFIED_OK" : "FAILED") << "\",\n";
        f << "  \"song_cross_validation_matched\": " << (ok ? "true" : "false") << ",\n";
        f << "  \"totals\": {\n";
        f << "    \"total_graphs\": " << totals.total_graphs << ",\n";
        f << "    \"max_nu\": " << totals.max_nu << ",\n";
        f << "    \"song_strict_drops\": " << totals.song_strict_drops << ",\n";
        f << "    \"thm1c_3895_1461_strict_drops\": " << totals.thm1c_3895_1461_strict_drops << ",\n";
        f << "    \"thm1a_413_155_strict_drops\": " << totals.thm1a_413_155_strict_drops << ",\n";
        f << "    \"thm1_365_137_strict_drops\": " << totals.thm1_365_137_strict_drops << ",\n";
        f << "    \"c_delta_gt_q\": " << totals.c_delta_gt_q << ",\n";
        f << "    \"violations_tuza_bounds\": " << totals.violations_tuza_bounds << ",\n";
        f << "    \"violations_song\": " << totals.violations_song << ",\n";
        f << "    \"violations_3895_1461\": " << totals.violations_3895_1461 << ",\n";
        f << "    \"violations_413_155\": " << totals.violations_413_155 << ",\n";
        f << "    \"violations_365_137\": " << totals.violations_365_137 << "\n";
        f << "  },\n";
        f << "  \"by_n\": [\n";
        for (size_t i = 0; i < levels.size(); ++i) {
            const auto& s = levels[i];
            f << "    {\"n\": " << s.n
              << ", \"total_graphs\": " << s.total_graphs
              << ", \"song_strict_drops\": " << s.song_strict_drops
              << ", \"thm1c_3895_1461_strict_drops\": " << s.thm1c_3895_1461_strict_drops
              << ", \"thm1a_413_155_strict_drops\": " << s.thm1a_413_155_strict_drops
              << ", \"thm1_365_137_strict_drops\": " << s.thm1_365_137_strict_drops
              << ", \"c_delta_gt_q\": " << s.c_delta_gt_q
              << ", \"violations_3895_1461\": " << s.violations_3895_1461
              << ", \"violations_365_137\": " << s.violations_365_137
              << "}" << (i + 1 < levels.size() ? "," : "") << "\n";
        }
        f << "  ],\n";
        f << "  \"grouped_n_1_to_5\": {\n";
        f << "    \"total_graphs\": " << n15_total << ",\n";
        f << "    \"song_strict_drops\": " << n15_song << ",\n";
        f << "    \"thm1c_3895_1461_strict_drops\": " << n15_3895 << ",\n";
        f << "    \"thm1a_413_155_strict_drops\": " << n15_413 << ",\n";
        f << "    \"thm1_365_137_strict_drops\": " << n15_365 << ",\n";
        f << "    \"c_delta_gt_q\": " << n15_cdq << "\n";
        f << "  },\n";
        f << "  \"benchmarks\": [\n";
        for (size_t i = 0; i < benches.size(); ++i) {
            const auto& b = benches[i];
            f << "    {\"label\": \"" << b.label << "\""
              << ", \"nu\": " << b.nu
              << ", \"c_delta\": " << b.c_delta
              << ", \"q\": " << b.q
              << ", \"floor_8_3\": " << b.floor_8_3
              << ", \"floor_song\": " << b.floor_song
              << ", \"floor_3895_1461\": " << b.floor_3895_1461
              << ", \"floor_413_155\": " << b.floor_413_155
              << ", \"floor_365_137\": " << b.floor_365_137
              << "}" << (i + 1 < benches.size() ? "," : "") << "\n";
        }
        f << "  ]\n";
        f << "}\n";
    }

    if (!ok) return 1;
    std::cout << "\nVERIFIED_OK: All 2,131,019 labeled graphs on n <= 7 passed with 0 violations.\n";
    return 0;
}
