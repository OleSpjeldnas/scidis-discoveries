// PESPlib v2 Dual Solver:
//   1. Exact reduction with checked finite-cost range guard (core.hpp)
//   2. Warm phase from raw (v1 soft FP32 DP + cycle sep + merge) OR --init-cert
//   3. Exact integer-grid (int64) hard half-difference polishing (note: one double mean
//      is used solely to center the update shift; all DP, messages, residuals, and certificate
//      bounds are exact integer arithmetic in units of 1/den)
//   4. Shared internal fill-edge differences (mode 1: physical only, mode 2: + recurrent virtual)
//   4b. Soft FP32 re-anneal of the fixed pool with shared fills active, then hard sweeps
//   5. Atomic v2 certificate export (checked by checker_v2.py)
#include "core.hpp"
#include "clu.hpp"
#include "hard.hpp"
#include <deque>
#include <fstream>
#include <numeric>
#include <queue>
#include <random>
#include <unordered_set>

// Run v1-style soft FP32 phase 1 directly from raw instance to produce warm clusters & prices.
static void run_warm_phase_from_raw(
    const Inst& I, const std::map<int, int>& id, const std::vector<int>& inv,
    double tl, int nt, double e0, double e1, int maxlen, int addn, int sw, int smax,
    double om, double sch, int mtry, int den,
    std::vector<std::vector<std::pair<int, int>>>& out_edges,
    std::vector<std::vector<std::array<i64, T>>>& out_tabs,
    int seed_val) {
  out_edges.clear();
  out_tabs.clear();
  int n = (int)inv.size();
  if (n == 0) return;

  double t0 = now();
  std::vector<EdgeS> E;
  std::vector<std::vector<std::pair<int, int>>> G(n);
  double ws = 0;
  for (auto& a : I.arcs) ws += a.W;
  double sc = ws / std::max<size_t>(1, I.arcs.size());
  if (sc <= 0) sc = 1.0;
  const float M = 3000.0f;
  for (auto& k : I.adj)
    for (auto& f : k.second)
      if (k.first < f.first) {
        EdgeS e;
        e.u = id.at(k.first);
        e.v = id.at(f.first);
        e.ex = f.second;
        for (int r = 0; r < T; r++) e.c[r] = std::min<double>(M, f.second[r] / sc);
        e.r = e.c;
        G[e.u].push_back({e.v, (int)E.size()});
        G[e.v].push_back({e.u, (int)E.size()});
        E.push_back(e);
      }
  size_t nE = E.size();
  if (nE == 0) return;

  std::vector<std::unique_ptr<Clu>> C;
  std::mt19937_64 rg(seed_val);
  std::vector<uint64_t> z(nE);
  for (auto& x : z) x = rg();
  std::vector<std::mutex> mu(nE);
  std::vector<Work> WK(nt);
  auto upd = [&](Clu& c, float eps, Work& W) {
    up(c, eps, W);
    auto edge = [&](int j, const V& O) {
      int e = c.e[j];
      V& m = c.m[j];
      V d;
      std::lock_guard<std::mutex> g(mu[e]);
      V& r = E[e].r;
      for (int x = 0; x < T; x++) d[x] = 0.5f * (r[x] - m[x] - O[x]) * (float)om;
      float s = 0;
      for (int x = 0; x < T; x++) s += d[x];
      s /= T;
      for (int x = 0; x < T; x++) {
        d[x] -= s;
        m[x] += d[x];
        r[x] -= d[x];
      }
      return d;
    };
    V z0;
    std::memset(&z0, 0, sizeof z0);
    for (size_t i = 0; i < c.Q.size(); i++)
      if (c.Q[i].s == 1) down(c, (int)i, &z0, nullptr, eps, W, edge);
    release(c, W);
  };
  auto eval = [&]() {
    std::vector<double> a(nt * 8, 0.0);
    for (auto& e : E) e.r = e.c;
    for (auto& c : C)
      for (size_t j = 0; j < c->e.size(); j++) sub(E[c->e[j]].r, c->m[j]);
    par(nt, C.size(), 4, [&](int t, size_t A, size_t Zz) {
      for (size_t i = A; i < Zz; i++) {
        auto& c = *C[i];
        double s = 0;
        for (auto& m : c.m) s += mn(m);
        double q = up(c, 0, WK[t]);
        release(c, WK[t]);
        c.gain = q - s;
        a[t * 8] += q;
      }
    });
    double h = 0;
    for (int t = 0; t < nt; t++) h += a[t * 8];
    for (auto& e : E) h += mn(e.r);
    return h * sc + I.cst;
  };
  std::atomic<uint64_t> seed{1};
  struct Cand {
    double g;
    std::vector<int> e;
    uint64_t h;
  };
  std::vector<std::vector<int>> inc(nE);
  auto separate = [&](int trees, double tau) {
    if (n == 0 || nE == 0) return;
    std::vector<std::vector<Cand>> R(nt);
    std::vector<V> rr(nE);
    std::vector<float> len(nE);
    par(nt, nE, 64, [&](int, size_t a, size_t b) {
      for (size_t e = a; e < b; e++) {
        rr[e] = E[e].r;
        float mi = mn(rr[e]);
        double s = 0;
        for (int x = 0; x < T; x++) {
          rr[e][x] -= mi;
          s += std::exp(-rr[e][x] / tau);
        }
        len[e] = (float)(std::log(s) + 0.15);
      }
    });
    par(nt, trees, 1, [&](int t, size_t a, size_t) {
      std::mt19937_64 g(seed.fetch_add(1) * 7919 + a);
      std::uniform_real_distribution<float> U(0.6f, 1.4f);
      int root = (int)(g() % n);
      std::vector<float> w(nE);
      for (size_t e = 0; e < nE; e++) w[e] = len[e] * U(g);
      std::vector<float> d(n, 1e30f);
      std::vector<int> pe(n, -1), pv(n, -1), dep(n, 0);
      std::priority_queue<std::pair<float, int>, std::vector<std::pair<float, int>>, std::greater<>> q;
      d[root] = 0;
      q.push({0, root});
      while (!q.empty()) {
        auto [x, u] = q.top();
        q.pop();
        if (x > d[u]) continue;
        for (auto& [v, e] : G[u])
          if (x + w[e] < d[v]) {
            d[v] = x + w[e];
            pe[v] = e;
            pv[v] = u;
            dep[v] = dep[u] + 1;
            q.push({d[v], v});
          }
      }
      std::vector<Cand> L;
      std::vector<int> es;
      for (size_t e = 0; e < nE; e++) {
        int u = E[e].u, v = E[e].v;
        // Skip edges unreachable from root in disconnected cores
        if (d[u] >= 1e29f || d[v] >= 1e29f) continue;
        if (pe[u] == (int)e || pe[v] == (int)e) continue;
        V F = rr[e], B;
        bool hb = false;
        int a1 = v, b1 = u;
        es.assign(1, (int)e);
        while (a1 != b1 && (int)es.size() <= maxlen) {
          if (dep[a1] >= dep[b1]) {
            int f = pe[a1];
            if (f < 0) break;
            es.push_back(f);
            V x = E[f].u == a1 ? rr[f] : rv(rr[f]), o;
            cv(F, x, o, 0);
            F = o;
            a1 = pv[a1];
          } else {
            int f = pe[b1];
            if (f < 0) break;
            es.push_back(f);
            V x = E[f].u == b1 ? rr[f] : rv(rr[f]);
            if (hb) {
              V o;
              cv(B, x, o, 0);
              B = o;
            } else {
              B = x;
              hb = true;
            }
            b1 = pv[b1];
          }
        }
        if (a1 != b1 || (int)es.size() > maxlen) continue;
        double gn = 1e30;
        if (hb) {
          for (int x = 0; x < T; x++) gn = std::min<double>(gn, F[x] + B[x]);
        } else {
          gn = F[0];
        }
        if (gn > 1e-3) {
          uint64_t h = 0;
          for (int f : es) h ^= z[f];
          L.push_back({gn, es, h});
        }
      }
      std::sort(L.begin(), L.end(), [](auto& x, auto& y) { return x.g > y.g; });
      if ((int)L.size() > addn / 4) L.resize(addn / 4);
      for (auto& x : L) R[t].push_back(std::move(x));
    });
    std::vector<Cand> A;
    for (auto& r : R)
      for (auto& x : r) A.push_back(std::move(x));
    std::sort(A.begin(), A.end(), [](auto& x, auto& y) { return x.g > y.g; });
    for (auto& x : inc) x.clear();
    for (size_t i = 0; i < C.size(); i++)
      for (int e : C[i]->e) inc[e].push_back((int)i);
    std::unordered_set<uint64_t> seen;
    std::vector<double> use(nE, 0);
    int ad = 0, nw = 0, in = 0;
    double tg = 0;
    std::unordered_map<int, int> cnt;
    for (auto& x : A) {
      if (ad >= addn) break;
      if (!seen.insert(x.h).second) continue;
      double mx = 0;
      for (int f : x.e) mx = std::max(mx, use[f]);
      if (mx >= 3) continue;
      for (int f : x.e) use[f] += 1;
      ad++;
      tg += x.g;
      cnt.clear();
      for (int f : x.e)
        for (int i : inc[f]) cnt[i]++;
      std::vector<std::pair<int, int>> o;
      for (auto& k : cnt) o.push_back({k.second, k.first});
      std::sort(o.rbegin(), o.rend());
      bool done = false;
      for (size_t k = 0; k < o.size() && k < 30; k++) {
        if (o[k].first == (int)x.e.size()) {
          in++;
          done = true;
          break;
        }
        Clu& c = *C[o[k].second];
        if (c.e.size() + x.e.size() - o[k].first > (size_t)smax) continue;
        std::vector<int> es2 = c.e;
        for (int f : x.e)
          if (std::find(c.e.begin(), c.e.end(), f) == c.e.end()) es2.push_back(f);
        if (!build(E, es2, 2, nullptr)) continue;
        for (size_t j = c.e.size(); j < es2.size(); j++) inc[es2[j]].push_back(o[k].second);
        c.e = es2;
        V zz;
        std::memset(&zz, 0, sizeof(V));
        c.m.resize(es2.size(), zz);
        build(E, c.e, 2, &c);
        c.age = 0;
        done = true;
        break;
      }
      if (done) continue;
      nw++;
      auto c = std::make_unique<Clu>();
      c->e = x.e;
      V zz;
      std::memset(&zz, 0, sizeof(V));
      c->m.assign(x.e.size(), zz);
      build(E, c->e, 2, c.get());
      for (int f : x.e) inc[f].push_back((int)C.size());
      C.push_back(std::move(c));
    }
    printf("   [warm] sep: cand %zu added %d new %d inside %d gain %.0f\n", A.size(), ad, nw, in, tg * sc);
    fflush(stdout);
  };
  auto merge = [&](int tries) {
    std::vector<int> ord(C.size());
    for (size_t i = 0; i < ord.size(); i++) ord[i] = (int)i;
    std::sort(ord.begin(), ord.end(), [&](int a, int b) { return C[a]->e.size() < C[b]->e.size(); });
    for (auto& x : inc) x.clear();
    for (size_t i = 0; i < C.size(); i++)
      for (int e : C[i]->e) inc[e].push_back((int)i);
    int mg = 0;
    std::vector<char> busy(C.size(), 0);
    std::vector<int> par2(C.size(), -1);
    par(nt, ord.size(), 4, [&](int, size_t a, size_t b) {
      std::unordered_map<int, int> cnt;
      for (size_t q = a; q < b; q++) {
        int i = ord[q];
        auto& c = *C[i];
        cnt.clear();
        for (int e : c.e)
          for (int k : inc[e])
            if (k != i && (C[k]->e.size() > c.e.size() || (C[k]->e.size() == c.e.size() && k > i))) cnt[k]++;
        std::vector<std::pair<int, int>> o;
        for (auto& k : cnt) o.push_back({k.second, k.first});
        std::sort(o.rbegin(), o.rend());
        for (int k = 0; k < (int)o.size() && k < tries; k++) {
          auto& d = *C[o[k].second];
          if (d.e.size() + c.e.size() - o[k].first > (size_t)smax) continue;
          std::vector<int> u = d.e;
          std::unordered_set<int> in(d.e.begin(), d.e.end());
          for (int e : c.e)
            if (!in.count(e)) u.push_back(e);
          if (build(E, u, 2, nullptr)) {
            par2[i] = o[k].second;
            break;
          }
        }
      }
    });
    for (int i : ord) {
      int j = par2[i];
      if (j < 0 || busy[i] || busy[j]) continue;
      busy[i] = busy[j] = 1;
      auto& d = *C[j];
      auto& c = *C[i];
      std::unordered_map<int, int> at;
      for (size_t k = 0; k < d.e.size(); k++) at[d.e[k]] = (int)k;
      for (size_t k = 0; k < c.e.size(); k++) {
        auto it = at.find(c.e[k]);
        if (it != at.end()) addto(d.m[it->second], c.m[k]);
        else {
          d.e.push_back(c.e[k]);
          d.m.push_back(c.m[k]);
        }
      }
      build(E, d.e, 2, &d);
      d.age = 0;
      d.gain = 1e18;
      C[i].reset();
      mg++;
    }
    C.erase(std::remove_if(C.begin(), C.end(), [](auto& p) { return !p; }), C.end());
    return mg;
  };
  double eps = e0;
  int round = 0;
  separate(200, 1.0);
  while (now() - t0 < tl) {
    for (int s = 0; s < sw; s++) {
      std::shuffle(C.begin(), C.end(), rg);
      par(nt, C.size(), 1, [&](int t, size_t a, size_t b) {
        for (size_t i = a; i < b; i++) upd(*C[i], (float)eps, WK[t]);
      });
    }
    double h = eval();
    printf("[warm] r %d t %.1f eps %.4f clu %zu hard %.0f\n", round, now() - t0, eps, C.size(), h);
    fflush(stdout);
    size_t w = 0;
    for (size_t i = 0; i < C.size(); i++) {
      auto& c = *C[i];
      c.age++;
      if (c.age > 6 && c.gain * sc < 20) {
        for (size_t j = 0; j < c.e.size(); j++) addto(E[c.e[j]].r, c.m[j]);
      } else {
        if (w != i) C[w] = std::move(C[i]);
        w++;
      }
    }
    C.resize(w);
    if (now() - t0 < tl) separate(60, std::max(eps * 4, 0.05));
    if (mtry) merge(mtry);
    round++;
    eps = std::max(e1, e0 * std::pow(e1 / e0, std::min(1.0, (now() - t0) / (sch * tl))));
  }
  for (auto& cp : C) {
    if (cp->e.empty()) continue;
    std::vector<std::pair<int, int>> es;
    std::vector<std::array<i64, T>> tbs;
    for (size_t j = 0; j < cp->e.size(); j++) {
      int u = inv[E[cp->e[j]].u], v = inv[E[cp->e[j]].v];
      assert(u < v);
      es.push_back({u, v});
      std::array<i64, T> tb;
      for (int x = 0; x < T; x++) {
        i64 q = (i64)std::llround(cp->m[j][x] * sc * den);
        tb[x] = std::max<i64>(-M_LIM, std::min<i64>(M_LIM, q));
      }
      tbs.push_back(tb);
    }
    out_edges.push_back(std::move(es));
    out_tabs.push_back(std::move(tbs));
  }
}

int main(int ac, char** av) {
  if (ac < 3) {
    fprintf(stderr, "Usage: %s INSTANCE.txt OUT_PREFIX [options]\n", av[0]);
    return 1;
  }
  const char* inst_path = av[1];
  const char* out_prefix = av[2];
  int nt = 4, den = 16, polish_sw = 0, share_fills = 2, post_sw = 36;
  double from_raw_sec = 0, polish_sec = 600, soft_sec = 0;
  std::string init_cert, sol_path;
  int seed = 1;
  int warm_addn = 2000, warm_sw = 10, warm_smax = 2000, warm_mtry = 10;
  double warm_e0 = 0.05, warm_e1 = 0.01, warm_om = 1.8, warm_sch = 0.9;
  for (int i = 3; i < ac; i++) {
    std::string k = av[i];
    auto need = [&]() {
      if (++i >= ac) {
        fprintf(stderr, "Missing value for %s\n", k.c_str());
        exit(1);
      }
      return av[i];
    };
    if (k == "--threads") nt = atoi(need());
    else if (k == "--den") den = atoi(need());
    else if (k == "--init-cert") init_cert = need();
    else if (k == "--from-raw") from_raw_sec = atof(need());
    else if (k == "--polish-sweeps") polish_sw = atoi(need());
    else if (k == "--polish-sec") polish_sec = atof(need());
    else if (k == "--soft-sec") soft_sec = atof(need());
    else if (k == "--share-fills") share_fills = atoi(need());
    else if (k == "--post-sweeps") post_sw = atoi(need());
    else if (k == "--seed") seed = atoi(need());
    else if (k == "--sol") sol_path = need();
    else {
      fprintf(stderr, "Unknown option: %s\n", k.c_str());
      return 1;
    }
  }
  if (den < 1 || den > 1024 || nt < 1 || nt > 16 || share_fills < 0 || share_fills > 2) {
    fprintf(stderr, "Invalid options\n");
    return 1;
  }
  if (init_cert.empty() && from_raw_sec <= 0) {
    fprintf(stderr, "Specify either --init-cert PREFIX or --from-raw SEC\n");
    return 1;
  }

  double t0 = now();
  Inst I;
  I.load(inst_path);
  I.reduce(den);
  std::map<int, int> id;
  std::vector<int> inv;
  for (auto& k : I.adj) {
    int q = (int)id.size();
    id[k.first] = q;
    inv.push_back(k.first);
  }
  int n = (int)inv.size();
  double ws = 0;
  for (auto& a : I.arcs) ws += a.W;
  double avgW = ws / std::max<size_t>(1, I.arcs.size());
  i64 M_CAP = std::min<i64>(M_LIM / 2, (i64)std::llround(3000.0 * avgW * den));

  std::vector<EdgeI> E;
  std::map<std::pair<int, int>, int> edge_id;
  for (auto& k : I.adj)
    for (auto& f : k.second)
      if (k.first < f.first) {
        EdgeI e;
        e.u = id[k.first];
        e.v = id[f.first];
        e.real = true;
        for (int r = 0; r < T; r++) {
          if (f.second[r] >= INF) {
            e.fin[r] = false;
            e.c_base[r] = INF_DP;
          } else {
            e.fin[r] = true;
            e.c_base[r] = f.second[r] * (i64)den;
            if (e.c_base[r] >= FIN_LIMIT) fail_range("scaled edge cost >= FIN_LIMIT");
          }
        }
        e.c = e.c_base;
        e.r = e.c;
        edge_id[{k.first, f.first}] = (int)E.size();
        E.push_back(e);
      }
  size_t nE_phys = E.size();
  printf("dual_v2 core n=%d m_phys=%zu const=%lld avgW=%.1f den=%d M_CAP=%lld nt=%d\n",
         n, nE_phys, (long long)I.cst, avgW, den, (long long)M_CAP, nt);
  fflush(stdout);

  auto ensure_edge_i = [&](int orig_u, int orig_v) {
    assert(orig_u < orig_v);
    auto key = std::make_pair(orig_u, orig_v);
    auto it = edge_id.find(key);
    if (it != edge_id.end()) return it->second;
    EdgeI e;
    e.u = id.at(orig_u);
    e.v = id.at(orig_v);
    e.real = false;
    e.fin.fill(true);
    e.c_base.zero();
    e.c.zero();
    e.r.zero();
    int eid = (int)E.size();
    edge_id[key] = eid;
    E.push_back(e);
    return eid;
  };

  std::vector<std::unique_ptr<CluI>> C;
  if (!init_cert.empty()) {
    std::ifstream js(init_cert + ".json");
    FILE* fp = fopen((init_cert + ".bin").c_str(), "rb");
    if (!js.is_open() || !fp) {
      fprintf(stderr, "Failed to open init cert %s\n", init_cert.c_str());
      return 1;
    }
    std::string line;
    if (!std::getline(js, line)) {
      fprintf(stderr, "Empty cert json\n");
      return 1;
    }
    std::string den_pat = "\"den\":" + std::to_string(den);
    std::string den_pat2 = "\"den\": " + std::to_string(den);
    if (line.find(den_pat) == std::string::npos && line.find(den_pat2) == std::string::npos) {
      fprintf(stderr, "init-cert den mismatch (expected %d)\n", den);
      return 1;
    }
    while (std::getline(js, line)) {
      auto start = line.find("\"edges\":[");
      if (start == std::string::npos) continue;
      auto c = std::make_unique<CluI>();
      const char* p = line.c_str() + start + 9;
      while (*p == ' ') p++;
      if (*p == ']') {
        fprintf(stderr, "Empty cluster in init cert\n");
        return 1;
      }
      do {
        int a, b, len;
        int32_t tbl[T];
        if (sscanf(p, " [%d , %d]%n", &a, &b, &len) != 2 || fread(tbl, 4, T, fp) != T) {
          fprintf(stderr, "Failed reading init cert cluster\n");
          return 1;
        }
        if (a >= b || !id.count(a) || !id.count(b)) {
          fprintf(stderr, "Bad edge [%d,%d] in init cert\n", a, b);
          return 1;
        }
        int eid = ensure_edge_i(a, b);
        VI v;
        for (int r = 0; r < T; r++) v[r] = E[eid].fin[r] ? (i64)tbl[r] : 0;
        c->e.push_back(eid);
        c->m.push_back(v);
        p += len;
        while (*p == ' ') p++;
        if (*p != ',') break;
        p++;
      } while (true);
      if (!build_i(E, c->e, 2, c.get())) {
        fprintf(stderr, "Cluster width>2 in init cert\n");
        return 1;
      }
      C.push_back(std::move(c));
    }
    if (fgetc(fp) != EOF) {
      fprintf(stderr, "Trailing bytes in init cert.bin\n");
      return 1;
    }
    fclose(fp);
    printf("loaded init cert: clusters=%zu edges_total=%zu (virt=%zu) t=%.2f\n",
           C.size(), E.size(), E.size() - nE_phys, now() - t0);
  } else {
    std::vector<std::vector<std::pair<int, int>>> we;
    std::vector<std::vector<std::array<i64, T>>> wt;
    run_warm_phase_from_raw(I, id, inv, from_raw_sec, nt, warm_e0, warm_e1, 60, warm_addn,
                            warm_sw, warm_smax, warm_om, warm_sch, warm_mtry, den, we, wt, seed);
    for (size_t i = 0; i < we.size(); i++) {
      auto c = std::make_unique<CluI>();
      for (size_t j = 0; j < we[i].size(); j++) {
        int eid = ensure_edge_i(we[i][j].first, we[i][j].second);
        VI v;
        for (int r = 0; r < T; r++) v[r] = E[eid].fin[r] ? wt[i][j][r] : 0;
        c->e.push_back(eid);
        c->m.push_back(v);
      }
      if (!build_i(E, c->e, 2, c.get())) {
        fprintf(stderr, "Warm cluster width>2\n");
        return 1;
      }
      C.push_back(std::move(c));
    }
    printf("warm phase done: clusters=%zu t=%.2f\n", C.size(), now() - t0);
  }
  fflush(stdout);

  std::deque<std::mutex> mu(E.size());
  auto sync_mu = [&]() {
    while (mu.size() < E.size()) mu.emplace_back();
  };
  std::vector<WorkI> WK(nt);

  auto recompute_residuals = [&]() {
    for (auto& e : E) {
      e.c = e.c_base;
      for (int r = 0; r < T; r++)
        if (!e.fin[r]) e.c[r] = INF_DP;
      e.r = e.c;
    }
    for (auto& cp : C) {
      for (size_t j = 0; j < cp->e.size(); j++) {
        EdgeI& e = E[cp->e[j]];
        for (int r = 0; r < T; r++)
          if (e.fin[r]) e.r[r] -= cp->m[j][r];
      }
    }
  };

  auto exact_eval = [&](i64* out_tot = nullptr) -> i64 {
    recompute_residuals();
    std::vector<i64> a(nt * 8, 0);
    par(nt, C.size(), 4, [&](int t, size_t A, size_t Z) {
      for (size_t i = A; i < Z; i++) {
        i64 q = up_i(*C[i], WK[t], E, true);
        release_i(*C[i], WK[t]);
        assert(q < INF_GUARD);
        a[t * 8] += q;
      }
    });
    i64 tot = 0;
    for (int t = 0; t < nt; t++) tot += a[t * 8];
    for (auto& e : E) {
      i64 mv = INF_DP;
      for (int r = 0; r < T; r++)
        if (e.fin[r]) mv = std::min(mv, e.r[r]);
      assert(mv < INF_GUARD);
      tot += mv;
    }
    if (out_tot) *out_tot = tot;
    i64 q = (-tot) >= 0 ? ((-tot) / den) : -((tot + den - 1) / den);
    return I.cst - q;
  };

  std::vector<int> diag_pi;
  if (!sol_path.empty()) {
    std::map<int, int> sol;
    FILE* sf = fopen(sol_path.c_str(), "r");
    if (!sf) {
      fprintf(stderr, "Cannot open --sol %s\n", sol_path.c_str());
      return 1;
    }
    int k, v;
    while (fscanf(sf, "%d; %d", &k, &v) == 2) sol[k] = v;
    fclose(sf);
    int maxv = 0;
    for (auto& a : I.arcs) maxv = std::max(maxv, std::max(a.u, a.v));
    std::vector<std::vector<std::pair<int, int>>> H(maxv + 1);
    for (auto& a : I.arcs) {
      H[a.u].push_back({a.v, sol.at(a.id)});
      H[a.v].push_back({a.u, -sol.at(a.id)});
    }
    diag_pi.assign(maxv + 1, -1);
    for (int s = 0; s <= maxv; s++) {
      if (diag_pi[s] >= 0 || H[s].empty()) continue;
      diag_pi[s] = 0;
      std::vector<int> q{s};
      for (size_t i = 0; i < q.size(); i++)
        for (auto [u, d] : H[q[i]]) {
          int x = ((diag_pi[q[i]] + d) % T + T) % T;
          if (diag_pi[u] < 0) {
            diag_pi[u] = x;
            q.push_back(u);
          } else {
            assert(diag_pi[u] == x);
          }
        }
    }
  }

  auto print_diag = [&](const char* tag) {
    i64 tot = 0;
    i64 lb = exact_eval(&tot);
    if (!diag_pi.empty()) {
      i64 R_ex = 0, K_ex = 0;
      long pos_c = 0;
      for (auto& e : E) {
        int st = (diag_pi[inv[e.v]] - diag_pi[inv[e.u]] + T) % T;
        assert(e.fin[st]);
        i64 mv = INF_DP;
        for (int r = 0; r < T; r++)
          if (e.fin[r]) mv = std::min(mv, e.r[r]);
        R_ex += (e.r[st] - mv);
      }
      for (auto& cp : C) {
        i64 ob = 0;
        for (size_t j = 0; j < cp->e.size(); j++) {
          EdgeI& e = E[cp->e[j]];
          int st = (diag_pi[inv[e.v]] - diag_pi[inv[e.u]] + T) % T;
          ob += cp->m[j][st];
        }
        i64 lo = up_i(*cp, WK[0], E, true);
        release_i(*cp, WK[0]);
        assert(lo <= ob);
        K_ex += (ob - lo);
        if (ob > lo) pos_c++;
      }
      printf("[%s] LB=%lld raw=%.4f R=%.4f K=%.4f pos_clu=%ld/%zu virt=%zu t=%.2f\n",
             tag, (long long)lb, I.cst + (double)tot / den,
             (double)R_ex / den, (double)K_ex / den, pos_c, C.size(), E.size() - nE_phys, now() - t0);
    } else {
      printf("[%s] LB=%lld raw=%.4f clu=%zu virt=%zu t=%.2f\n",
             tag, (long long)lb, I.cst + (double)tot / den, C.size(), E.size() - nE_phys, now() - t0);
    }
    fflush(stdout);
    return tot;
  };

  auto hard_update_cluster = [&](CluI& c, WorkI& W) {
    up_i(c, W, E, true);
    auto edge = [&](int j, const VI& O) {
      int eid = c.e[j];
      EdgeI& e = E[eid];
      VI& m = c.m[j];
      VI d;
      d.zero();
      std::lock_guard<std::mutex> g(mu[eid]);
      i64 o_min = INF_DP;
      int cnt = 0;
      for (int x = 0; x < T; x++)
        if (e.fin[x] && O[x] < INF_GUARD) {
          o_min = std::min(o_min, O[x]);
          cnt++;
        }
      if (cnt == 0) return d;
      i64 o_cap = o_min + M_CAP;
      i64 raw[T];
      double sum = 0;
      int nfin = 0;
      for (int x = 0; x < T; x++) {
        if (!e.fin[x]) continue;
        i64 ox = O[x] >= INF_GUARD ? o_cap : O[x];
        raw[x] = e.r[x] - m[x] - ox;
        sum += (double)raw[x]; // centering heuristic only; DP & certificate are exact int64
        nfin++;
      }
      i64 mean = (i64)std::llround(sum / nfin);
      for (int x = 0; x < T; x++) {
        if (!e.fin[x]) {
          d[x] = 0;
          continue;
        }
        i64 num = raw[x] - mean;
        i64 dx = num >= 0 ? (num + 1) / 2 : -((-num + 1) / 2);
        i64 mnew = std::max<i64>(-M_LIM, std::min<i64>(M_LIM, m[x] + dx));
        dx = mnew - m[x];
        d[x] = dx;
        m[x] = mnew;
        e.r[x] -= dx;
      }
      return d;
    };
    VI z0;
    z0.zero();
    for (size_t i = 0; i < c.Q.size(); i++)
      if (c.Q[i].s == 1) down_i(c, (int)i, &z0, nullptr, W, E, edge);
    release_i(c, W);
  };

  std::mt19937_64 rg(seed * 1315423911ULL + 7);
  std::vector<size_t> c_ord(C.size());
  std::iota(c_ord.begin(), c_ord.end(), 0);
  auto run_sweeps = [&](int nsw, double max_sec, const char* phase_tag) {
    if (c_ord.empty()) return;
    recompute_residuals();
    double ts = now();
    for (int s = 1; s <= nsw && (now() - ts) < max_sec; s++) {
      std::shuffle(c_ord.begin(), c_ord.end(), rg);
      par(nt, c_ord.size(), 1, [&](int t, size_t a, size_t b) {
        for (size_t i = a; i < b; i++) hard_update_cluster(*C[c_ord[i]], WK[t]);
      });
      if (s == 1 || s == 5 || s == 10 || s % 20 == 0 || s == nsw) {
        i64 tot = 0;
        i64 lb = exact_eval(&tot);
        printf("  [%s] sw %d LB=%lld raw=%.4f dt=%.2f\n", phase_tag, s, (long long)lb, I.cst + (double)tot / den, now() - ts);
        fflush(stdout);
      }
    }
  };

  auto write_cert = [&](const char* prefix) {
    std::string b = prefix;
    std::string jtmp = b + ".json.tmp", btmp = b + ".bin.tmp";
    FILE* f = fopen(jtmp.c_str(), "w");
    FILE* g = fopen(btmp.c_str(), "wb");
    if (!f || !g) {
      fprintf(stderr, "Failed writing cert %s\n", prefix);
      exit(1);
    }
    fprintf(f, "{\"den\":%d,\"ops\":[", den);
    for (size_t i = 0; i < I.ops.size(); i++) {
      auto& o = I.ops[i];
      if (o.k == 'E') fprintf(f, "%s[\"E\",%d]", i ? "," : "", o.n);
      else fprintf(f, "%s[\"C\",%d,%d]", i ? "," : "", o.n, o.a);
    }
    fprintf(f, "],\n\"clusters\":[");
    for (size_t i = 0; i < C.size(); i++) {
      auto& c = *C[i];
      fprintf(f, "%s\n{\"edges\":[", i ? "," : "");
      for (size_t j = 0; j < c.e.size(); j++) {
        EdgeI& e = E[c.e[j]];
        fprintf(f, "%s[%d,%d]", j ? "," : "", inv[e.u], inv[e.v]);
        int32_t t[T];
        for (int x = 0; x < T; x++) {
          i64 q = e.fin[x] ? c.m[j][x] : 0;
          assert(q >= -2000000000LL && q <= 2000000000LL);
          t[x] = (int32_t)q;
        }
        fwrite(t, 4, T, g);
      }
      fprintf(f, "],\"order\":[");
      for (size_t j = 0; j < c.ord.size(); j++) fprintf(f, "%s%d", j ? "," : "", inv[c.ord[j]]);
      fprintf(f, "]}");
    }
    fprintf(f, "]}\n");
    fclose(f);
    fclose(g);
    rename(jtmp.c_str(), (b + ".json").c_str());
    rename(btmp.c_str(), (b + ".bin").c_str());
  };

  // Soft FP32 re-anneal on the fixed pool with all shared fills active (eps 0.002 -> 0.0001).
  // Heuristic only: its prices are rounded to the 1/den grid and re-evaluated in exact integers.
  auto soft_reanneal = [&](double sec) {
    const float FB = 1000, CAP = 100, OM = 1.8f, BIG = 1e6f;
    const double e0 = 0.002, e1 = 0.0001, ts = now();
    size_t m = E.size(), k = C.size();
    std::vector<EdgeS> S(m);
    std::vector<V> forb(m);  // 1 on forbidden residues, which stay pinned at FB in every factor
    for (size_t e = 0; e < m; e++) {
      S[e].u = E[e].u;
      S[e].v = E[e].v;
      for (int r = 0; r < T; r++) {
        forb[e][r] = !E[e].fin[r];
        S[e].c[r] = E[e].fin[r] ? std::min(3000.0, E[e].c_base[r] / (den * avgW)) : FB;
      }
    }
    std::vector<Clu> D(k);
    for (size_t i = 0; i < k; i++) {
      D[i].e = C[i]->e;
      D[i].m.resize(D[i].e.size());
      if (!build(S, D[i].e, 2, &D[i])) fail_range("soft cluster width>2");
      for (size_t j = 0; j < D[i].e.size(); j++) {
        const EdgeI& e = E[D[i].e[j]];
        i64 lo = INF;
        for (int r = 0; r < T; r++) if (e.fin[r]) lo = std::min(lo, C[i]->m[j][r]);
        for (int r = 0; r < T; r++)
          D[i].m[j][r] = e.fin[r] ? std::min<double>(FB, (C[i]->m[j][r] - lo) / (den * avgW)) : FB;
      }
    }
    std::vector<Work> W(nt);
    std::vector<int> ord(k);
    std::iota(ord.begin(), ord.end(), 0);
    int sw = 0;
    for (double fr; (fr = (now() - ts) / sec) < 1; sw++) {
      float eps = (float)(e0 * std::pow(e1 / e0, std::min(1.0, fr / 0.9)));
      if (sw % 10 == 0) {  // rebuild residuals to remove FP32 drift
        for (auto& e : S) e.r = e.c;
        for (auto& c : D)
          for (size_t j = 0; j < c.e.size(); j++)
            for (int r = 0; r < T; r++) S[c.e[j]].r[r] -= (1 - forb[c.e[j]][r]) * c.m[j][r];
      }
      std::shuffle(ord.begin(), ord.end(), rg);
      par(nt, k, 1, [&](int t, size_t a, size_t) {
        Clu& c = D[ord[a]];
        up(c, eps, W[t]);
        auto edge = [&](int j, const V& O) {
          int e = c.e[j];
          V &mj = c.m[j], &f = forb[e], d;
          std::lock_guard<std::mutex> g(mu[e]);
          V& r = S[e].r;
          float lo = 1e30f, mm = 1e30f;
          for (int x = 0; x < T; x++) lo = std::min(lo, O[x] + f[x] * BIG);
          for (int x = 0; x < T; x++) d[x] = 0.5f * OM * (r[x] - mj[x] - std::min(O[x], lo + CAP));
          for (int x = 0; x < T; x++) mm = std::min(mm, mj[x] + d[x] + f[x] * BIG);
          for (int x = 0; x < T; x++) {  // recentre: new message has minimum 0
            d[x] = (d[x] - mm) * (1 - f[x]);
            mj[x] += d[x];
            r[x] -= d[x];
          }
          return d;
        };
        V z0;
        std::memset(&z0, 0, sizeof z0);
        for (size_t i = 0; i < c.Q.size(); i++)
          if (c.Q[i].s == 1) down(c, (int)i, &z0, nullptr, eps, W[t], edge);
        release(c, W[t]);
      });
    }
    for (size_t i = 0; i < k; i++)
      for (size_t j = 0; j < D[i].e.size(); j++)
        for (int r = 0; r < T; r++)
          C[i]->m[j][r] = E[D[i].e[j]].fin[r]
              ? std::max<i64>(-M_LIM, std::min<i64>(M_LIM, std::llround(D[i].m[j][r] * avgW * den))) : 0;
    printf("  [soft] sweeps %d dt=%.2f\n", sw, now() - ts);
    print_diag("after_soft");
  };

  // Phase A: Initial evaluation & exact-grid hard polishing
  print_diag("start");
  if (polish_sw > 0) run_sweeps(polish_sw, polish_sec, "polish");
  print_diag("after_polish");

  // Phase B: Shared internal fill-edge differences
  if (share_fills > 0 && !C.empty()) {
    std::map<std::pair<int, int>, int> freq;
    for (auto& cp : C)
      for (auto& q : cp->Q)
        for (int k = 0; k < q.s; k++)
          if (q.m[k].empty()) {
            int u = cp->ord[q.v], v = cp->ord[q.S[k]];
            auto key = std::minmax(inv[u], inv[v]);
            freq[key]++;
          }
    int phys_added = 0, virt_added = 0;
    size_t prevE = E.size();
    for (auto& cp : C)
      for (auto& q : cp->Q)
        for (int k = 0; k < q.s; k++)
          if (q.m[k].empty()) {
            int u = cp->ord[q.v], v = cp->ord[q.S[k]];
            auto key = std::make_pair(std::min(inv[u], inv[v]), std::max(inv[u], inv[v]));
            bool exists = edge_id.count(key) > 0;
            if (!exists) {
              if (share_fills == 1 || freq[key] < 2) continue;
            }
            int eid = ensure_edge_i(key.first, key.second);
            if (eid < (int)nE_phys) phys_added++;
            else virt_added++;
            q.m[k].push_back((int)cp->m.size());
            VI z;
            z.zero();
            cp->m.push_back(z);
            cp->e.push_back(eid);
            cp->fwd.push_back(inv[u] < inv[v]);
          }
    sync_mu();
    printf("shared fills (mode %d): +%d phys copies, +%d virt copies across +%zu new virtual pairs\n",
           share_fills, phys_added, virt_added, E.size() - prevE);
    fflush(stdout);
    print_diag("after_share_init");
    if (soft_sec > 0) soft_reanneal(soft_sec);
    if (post_sw > 0) run_sweeps(post_sw, polish_sec, "share");
    print_diag("after_share");
  }

  write_cert(out_prefix);
  i64 fin_tot = 0;
  i64 fin_lb = exact_eval(&fin_tot);
  printf("FINAL_LB %lld raw=%.4f clusters=%zu virt=%zu out=%s t=%.2f\n",
         (long long)fin_lb, I.cst + (double)fin_tot / den, C.size(), E.size() - nE_phys, out_prefix, now() - t0);
  fflush(stdout);
  return 0;
}
