// PESPlib v2 Primal Solver:
//   1. Multi-start annealed blocked Gibbs over random induced forests (from v1) OR --init-sol
//   2. Automatic narrow-arc tree/line decomposition (clean fallback if not directed trees)
//   3. Fixed-winding minimum-weight closure descent (Dinic max-flow)
//   4. Exact tree-DP single / mixed / star multi-tree moves
#include "core.hpp"
#include <cassert>
#include <mutex>
#include <numeric>
#include <random>

static inline float fl(float x) {
  int32_t i;
  std::memcpy(&i, &x, 4);
  int32_t e = (i - 0x3f3504f3) >> 23;
  i -= e << 23;
  float m;
  std::memcpy(&m, &i, 4);
  float z = (m - 1) / (m + 1), y = z * z;
  return e * 0.693147181f + 2 * z * (1 + y * (.333333333f + y * (.2f + y * (.142857143f + y * .111111111f))));
}

struct K { float d[2][2 * T]; };
struct GE { int u, v; };
struct Gr {
  int n = 0;
  std::vector<GE> E;
  std::vector<K> Q;
  std::vector<float> emin, eavg;
  void fin() {
    int m = (int)E.size();
    emin.resize(m);
    eavg.resize(m);
    for (int e = 0; e < m; e++) {
      auto& d = Q[e].d;
      float a = 0, b = 1e30f;
      for (int r = 0; r < T; r++) {
        d[0][r + T] = d[0][r];
        int q = (T - r) % T;
        d[1][q] = d[1][q + T] = d[0][r];
        a += std::min(60.f, d[0][r]) / T;
        b = std::min(b, d[0][r]);
      }
      emin[e] = b;
      eavg[e] = std::max(a, b);
    }
  }
  double cost(const std::vector<int>& p) const {
    double c = 0;
    for (size_t e = 0; e < E.size(); e++) c += Q[e].d[0][(p[E[e].v] - p[E[e].u] + T) % T];
    return c;
  }
};

typedef std::mt19937 Rng;

static double anneal(const Gr& g, std::vector<int>& p, double T0, double T1, double sec, Rng& rg, bool fresh) {
  int n = g.n, m = (int)g.E.size();
  auto& E = g.E;
  auto& Q = g.Q;
  if (m == 0 || n <= 1) return 0;
  double t0 = now();
  std::uniform_real_distribution<float> U(0, 1);
  std::vector<int> bp = p;
  double best = fresh ? 1e300 : g.cost(p);
  std::vector<int> ord(n), comp(n), par(n), seq, cl(n), sz(n), rep(n), st(n + 2), fi(n + 1), sh(n);
  std::vector<std::array<float, T>> L(n);
  std::vector<std::array<float, 2 * T>> R(n);
  std::vector<char> in(n);
  std::vector<std::pair<int, int>> li(2 * m);
  std::vector<std::pair<float, int>> key(m);
  auto find = [&](int x) {
    while (comp[x] != x) x = comp[x] = comp[comp[x]];
    return x;
  };
  for (long it = 0;; it++) {
    double fr = (now() - t0) / sec;
    if (fr >= 1) break;
    float Tm = fr > .95 ? 0 : (float)(T0 * std::pow(T1 / T0, fr / .95));
    int lim = 1;
    if (n > 16 && rg() % 4) lim = 2 + (int)std::exp(U(rg) * std::log(n / 8.0));
    std::iota(comp.begin(), comp.end(), 0);
    std::iota(cl.begin(), cl.end(), 0);
    int nc = n;
    if (lim > 1) {
      for (int e = 0; e < m; e++) {
        float f = Q[e].d[0][(p[E[e].v] - p[E[e].u] + T) % T] - g.emin[e];
        key[e] = {U(rg) * (.2f + f) / (g.eavg[e] - g.emin[e] + .01f), e};
      }
      std::sort(key.begin(), key.end());
      std::fill(sz.begin(), sz.end(), 1);
      for (auto& k : key) {
        int x = find(E[k.second].u), y = find(E[k.second].v);
        if (x == y || sz[x] + sz[y] > lim) continue;
        comp[x] = y;
        sz[y] += sz[x];
      }
      nc = 0;
      std::fill(rep.begin(), rep.end(), -1);
      for (int v = 0; v < n; v++) {
        int r = find(v);
        if (rep[r] < 0) rep[r] = nc++;
        cl[v] = rep[r];
      }
    }
    std::fill(st.begin(), st.begin() + nc + 1, 0);
    for (auto& e : E) {
      int x = cl[e.u], y = cl[e.v];
      if (x != y) st[x + 1]++, st[y + 1]++;
    }
    for (int i = 0; i < nc; i++) st[i + 1] += st[i];
    std::copy(st.begin(), st.begin() + nc, fi.begin());
    for (int e = 0; e < m; e++) {
      int x = cl[E[e].u], y = cl[E[e].v];
      if (x != y) li[fi[x]++] = {y, e * 2}, li[fi[y]++] = {x, e * 2 + 1};
    }
    std::fill(in.begin(), in.begin() + nc, 0);
    std::iota(comp.begin(), comp.begin() + nc, 0);
    std::iota(ord.begin(), ord.begin() + nc, 0);
    for (int i = nc - 1; i > 0; i--) std::swap(ord[i], ord[rg() % (i + 1)]);
    for (int q = 0; q < nc; q++) {
      int v = ord[q];
      int r[32], who[32], k = 0;
      bool ok = true;
      for (int j = st[v]; j < st[v + 1] && ok; j++)
        if (in[li[j].first]) {
          int w = li[j].first, c = find(w);
          bool dup = false;
          for (int i = 0; i < k; i++)
            if (r[i] == c) {
              if (who[i] == w) dup = true;
              else ok = false;
            }
          if (dup || !ok) continue;
          if (k == 32) {
            ok = false;
            break;
          }
          who[k] = w;
          r[k++] = c;
        }
      if (!ok) continue;
      in[v] = 1;
      for (int i = 0; i < k; i++) comp[r[i]] = v;
    }
    seq.clear();
    std::fill(par.begin(), par.begin() + nc, -2);
    for (int q = 0; q < nc; q++) {
      int s = ord[q];
      if (in[s] && par[s] == -2) {
        par[s] = -1;
        size_t h = seq.size();
        seq.push_back(s);
        while (h < seq.size()) {
          int u = seq[h++];
          for (int j = st[u]; j < st[u + 1]; j++) {
            int w = li[j].first;
            if (in[w] && par[w] == -2) {
              par[w] = u;
              seq.push_back(w);
            }
          }
        }
      }
    }
    for (int v : seq) {
      auto& l = L[v];
      l.fill(0);
      float* k = R[v].data();
      bool hk = par[v] >= 0;
      if (hk) std::fill(k, k + 2 * T, 0.f);
      for (int j = st[v]; j < st[v + 1]; j++) {
        int w = li[j].first, e = li[j].second >> 1;
        bool head = li[j].second & 1;
        int r0 = (p[E[e].v] - p[E[e].u] + T) % T;
        const float* q = head ? Q[e].d[0] + r0 : Q[e].d[1] + (T - r0) % T;
        if (!in[w])
          for (int x = 0; x < T; x++) l[x] += q[x];
        else if (w == par[v])
          for (int z = 0; z < T; z++) k[z] += q[z];
      }
      if (hk) std::memcpy(k + T, k, T * sizeof(float));
    }
    for (int i = (int)seq.size() - 1; i >= 0; i--) {
      int c = seq[i], q = par[c];
      if (q < 0) continue;
      float D[2 * T];
      for (int z = 0; z < T; z++) D[z] = D[z + T] = R[c][(T - z) % T];
      float b[T], H[T] = {0};
      for (int y = 0; y < T; y++) b[y] = 1e30f;
      for (int x = 0; x < T; x++) {
        float a = L[c][x];
        const float* w = D + T - x;
        for (int y = 0; y < T; y++) b[y] = std::min(b[y], a + w[y]);
      }
      if (Tm > 0) {
        float ie = .125f / Tm;
        for (int x = 0; x < T; x++) {
          float a = L[c][x];
          const float* w = D + T - x;
          for (int y = 0; y < T; y++) {
            float z = std::max(0.f, 1 + (b[y] - a - w[y]) * ie);
            z *= z;
            z *= z;
            H[y] += z * z;
          }
        }
        for (int y = 0; y < T; y++) b[y] -= Tm * fl(H[y]);
      }
      float mi = b[0];
      for (int y = 1; y < T; y++) mi = std::min(mi, b[y]);
      for (int y = 0; y < T; y++) L[q][y] += b[y] - mi;
    }
    std::fill(sh.begin(), sh.begin() + nc, 0);
    for (int c : seq) {
      float w[T];
      if (par[c] < 0)
        for (int x = 0; x < T; x++) w[x] = L[c][x];
      else {
        const float* k = R[c].data() + (T - sh[par[c]]) % T;
        for (int x = 0; x < T; x++) w[x] = L[c][x] + k[x];
      }
      int x = 0;
      for (int i = 1; i < T; i++)
        if (w[i] < w[x]) x = i;
      if (Tm > 0) {
        float mi = w[x], s = 0, z[T];
        for (int i = 0; i < T; i++) {
          float a = std::max(0.f, 1 + (mi - w[i]) * .125f / Tm);
          a *= a;
          a *= a;
          z[i] = a * a;
          s += z[i];
        }
        float u = U(rg) * s;
        x = 0;
        for (int i = 0; i < T; i++)
          if (z[i] > 0) {
            x = i;
            u -= z[i];
            if (u < 0) break;
          }
      }
      sh[c] = x;
    }
    for (int v = 0; v < n; v++) p[v] = (p[v] + sh[cl[v]]) % T;
    if (it % 8 == 0 || Tm == 0) {
      double c = g.cost(p);
      if (c < best - 1e-6) {
        best = c;
        bp = p;
      }
    }
  }
  p = bp;
  return best;
}

// Dinic max-flow for fixed-winding minimum-weight closure descent.
struct Flow {
  struct E { int v, rev; i64 cap; };
  std::vector<std::vector<E>> g;
  std::vector<int> d, k;
  explicit Flow(int n) : g(n), d(n), k(n) {}
  void add(int u, int v, i64 w) {
    E a{v, (int)g[v].size(), w}, b{u, (int)g[u].size(), 0};
    g[u].push_back(a);
    g[v].push_back(b);
  }
  i64 send(int x, int t, i64 f) {
    if (x == t) return f;
    for (int& i = k[x]; i < (int)g[x].size(); i++) {
      E& e = g[x][i];
      if (!e.cap || d[e.v] != d[x] + 1) continue;
      i64 z = send(e.v, t, std::min(f, e.cap));
      if (z) {
        e.cap -= z;
        g[e.v][e.rev].cap += z;
        return z;
      }
    }
    return 0;
  }
  i64 run(int s, int t) {
    i64 total = 0;
    for (;;) {
      std::fill(d.begin(), d.end(), -1);
      d[s] = 0;
      std::vector<int> q{s};
      for (size_t h = 0; h < q.size(); h++)
        for (auto& e : g[q[h]])
          if (e.cap && d[e.v] < 0) {
            d[e.v] = d[q[h]] + 1;
            q.push_back(e.v);
          }
      if (d[t] < 0) return total;
      std::fill(k.begin(), k.end(), 0);
      while (i64 z = send(s, t, INF)) total += z;
    }
  }
};

struct LineDecomp {
  bool valid = false;
  int maxv = 0;
  std::vector<std::vector<int>> in, lines;
  std::vector<int> out, line_of;
  std::unordered_map<int, Arc> by_id;
  std::vector<std::vector<std::pair<int, int>>> inc_wide;
  std::vector<std::vector<int>> adj_line;
  std::vector<std::vector<int>> adj_mat;
};

static LineDecomp detect_lines(const Inst& I) {
  LineDecomp ld;
  for (auto& a : I.arcs) {
    ld.maxv = std::max(ld.maxv, std::max(a.u, a.v));
    ld.by_id[a.id] = a;
  }
  int n = ld.maxv;
  ld.in.assign(n + 1, {});
  ld.out.assign(n + 1, 0);
  ld.line_of.assign(n + 1, -1);
  std::vector<char> used(n + 1, 0);
  for (auto& a : I.arcs) {
    used[a.u] = used[a.v] = 1;
    if (a.U - a.L < 58) {
      if (ld.out[a.u]) return ld;
      ld.in[a.v].push_back(a.u);
      ld.out[a.u] = a.id;
    }
  }
  for (int v = 1; v <= n; v++) {
    if (!used[v] || ld.out[v]) continue;
    std::vector<int> l{v};
    for (size_t ix = 0; ix < l.size(); ix++) {
      int u = l[ix];
      if (ld.line_of[u] >= 0) return ld;
      ld.line_of[u] = (int)ld.lines.size();
      for (int k : ld.in[u]) l.push_back(k);
    }
    std::reverse(l.begin(), l.end());
    ld.lines.push_back(std::move(l));
  }
  for (int v = 1; v <= n; v++)
    if (used[v] && ld.line_of[v] < 0) return ld;
  int m = (int)ld.lines.size();
  ld.inc_wide.assign(n + 1, {});
  ld.adj_mat.assign(m, std::vector<int>(m, 0));
  ld.adj_line.assign(m, {});
  for (auto& a : I.arcs) {
    if (a.U - a.L < 58) continue;
    int i = ld.line_of[a.u], j = ld.line_of[a.v];
    if (i == j) return ld;
    ld.inc_wide[a.u].push_back({a.id, -1});
    ld.inc_wide[a.v].push_back({a.id, +1});
    ld.adj_mat[i][j] = ld.adj_mat[j][i] = 1;
  }
  for (int i = 0; i < m; i++)
    for (int j = 0; j < m; j++)
      if (ld.adj_mat[i][j]) ld.adj_line[i].push_back(j);
  ld.valid = true;
  return ld;
}

static i64 slack_obj(const Inst& I, const std::vector<int>& x) {
  i64 z = 0;
  for (auto& a : I.arcs) z += (i64)x[a.id] * a.W;
  return z;
}

static bool is_slack_feasible(const Inst& I, const std::vector<int>& x) {
  for (auto& a : I.arcs)
    if (x[a.id] < 0 || x[a.id] > a.U - a.L) return false;
  return true;
}

static i64 fixed_winding_closure(const Inst& I, const LineDecomp& ld, std::vector<int>& x) {
  int n = ld.maxv;
  std::vector<i64> b(n + 1, 0);
  for (auto& a : I.arcs) {
    b[a.u] -= a.W;
    b[a.v] += a.W;
  }
  i64 total_gain = 0;
  for (;;) {
    Flow F(n + 2);
    i64 neg = 0;
    for (int v = 1; v <= n; v++) {
      if (b[v] < 0) {
        F.add(0, v, -b[v]);
        neg += b[v];
      } else if (b[v] > 0) {
        F.add(v, n + 1, b[v]);
      }
    }
    for (auto& a : I.arcs) {
      if (x[a.id] == 0) F.add(a.u, a.v, INF);
      if (x[a.id] == a.U - a.L) F.add(a.v, a.u, INF);
    }
    i64 mf = F.run(0, n + 1);
    i64 gain = -neg - mf;
    if (gain <= 0) break;
    i64 before = slack_obj(I, x);
    for (auto& a : I.arcs) x[a.id] += (F.d[a.v] >= 0) - (F.d[a.u] >= 0);
    assert(before - gain == slack_obj(I, x));
    total_gain += gain;
  }
  return total_gain;
}

static i64 star_dp_descent(const Inst& I, const LineDecomp& ld, std::vector<int>& x,
                           double deadline, bool verbose = false) {
  int m = (int)ld.lines.size(), n = ld.maxv;
  i64 total_gain = 0;
  const i64 FORB = FIN_LIMIT;
  const i64 DP_INF = (i64)1 << 60;
  std::vector<Fn> f0(n + 1), dp(n + 1);
  std::vector<std::array<int, T>> par_ch(n + 1);
  std::vector<int> sol(n + 1);
  struct Move { i64 gain; int line; std::vector<int> shifts; };

  for (int rnd = 0; rnd < 40 && now() < deadline; rnd++) {
    std::vector<std::vector<Fn>> cnt(m, std::vector<Fn>(m));
    std::vector<Fn> cost(m);
    for (auto& r : cnt)
      for (auto& fn : r) fn.fill(0);
    for (auto& fn : cost) fn.fill(0);
    for (auto& a : I.arcs) {
      if (a.U - a.L < 58) continue;
      int i = ld.line_of[a.u], j = ld.line_of[a.v];
      int r0 = x[a.id], wmax = a.U - a.L;
      for (int d = 0; d < T; d++) {
        int r = (r0 + d) % T;
        i64 delta = r > wmax ? FORB : (i64)(r - r0) * a.W;
        cnt[i][j][d] += delta;
        cnt[j][i][(T - d) % T] += delta;
        cost[i][(T - d) % T] += delta;
        cost[j][d] += delta;
      }
    }
    for (int v = 1; v <= n; v++) f0[v].fill(0);
    for (int i = 0; i < m; i++)
      for (int u : ld.lines[i])
        for (auto [id, sgn] : ld.inc_wide[u]) {
          auto& a = ld.by_id.at(id);
          int r0 = x[id], wmax = a.U - a.L;
          for (int d = 0; d < T; d++) {
            int r = (T + r0 + sgn * d) % T;
            f0[u][d] += (r > wmax ? FORB : (i64)(r - r0) * a.W);
          }
        }

    i64 maxgain = 0;
    int used = 1;
    std::vector<std::vector<std::vector<Move>>> options(m, std::vector<std::vector<Move>>(T));
    for (int i = 0; i < m; i++) {
      for (int idx = -1; idx < (int)ld.adj_line[i].size(); idx++) {
        int j = idx < 0 ? -1 : ld.adj_line[i][idx];
        for (int s = 0; s < (j < 0 ? 1 : T); s++) {
          i64 delta = j < 0 ? 0 : cost[j][s] - cnt[i][j][s];
          for (int u : ld.lines[i]) {
            Fn& cur = dp[u];
            cur = f0[u];
            for (int v : ld.in[u]) {
              auto& a = ld.by_id.at(ld.out[v]);
              int r0 = x[a.id], wmax = a.U - a.L;
              Fn nxt;
              nxt.fill(DP_INF);
              for (int r = 0; r <= wmax; r++) {
                int t = (T + r - r0) % T;
                i64 diff = (i64)(r - r0) * a.W;
                for (int d = 0; d < T; d++) {
                  int z = (d + t) % T;
                  if (dp[v][d] + diff < nxt[z]) {
                    nxt[z] = dp[v][d] + diff;
                    par_ch[v][z] = d;
                  }
                }
              }
              for (int d = 0; d < T; d++) cur[d] += nxt[d];
            }
            if (j >= 0 && s != 0) {
              for (auto [id, sgn] : ld.inc_wide[u]) {
                auto& a = ld.by_id.at(id);
                if (ld.line_of[sgn < 0 ? a.v : a.u] != j) continue;
                int r0 = x[id], wmax = a.U - a.L;
                for (int d = 0; d < T; d++) {
                  int t1 = (r0 + T + sgn * (d - s)) % T;
                  int t0 = (r0 + T + sgn * d) % T;
                  i64 h1 = t1 > wmax ? FORB : (i64)(t1 - r0) * a.W;
                  i64 h0 = t0 > wmax ? FORB : (i64)(t0 - r0) * a.W;
                  cur[d] += h1 - h0;
                }
              }
            }
          }
          Fn& root = dp[ld.lines[i].back()];
          auto best_it = std::min_element(root.begin(), root.end());
          i64 bv = *best_it;
          if (j >= 0 && bv < cnt[i][j][s]) {
            std::vector<int> sh(n + 1, 0);
            Move mv{cnt[i][j][s] - bv, i, {}};
            for (auto it = ld.lines[i].rbegin(); it != ld.lines[i].rend(); ++it) {
              int v = *it;
              sh[v] = ld.out[v] ? par_ch[v][sh[ld.by_id.at(ld.out[v]).v]] : (int)(best_it - root.begin());
            }
            mv.shifts.reserve(ld.lines[i].size());
            for (int v : ld.lines[i]) mv.shifts.push_back(sh[v]);
            options[j][s].push_back(std::move(mv));
          }
          if (bv + delta < -maxgain) {
            maxgain = -bv - delta;
            std::fill(sol.begin(), sol.end(), 0);
            if (j >= 0)
              for (int u : ld.lines[j]) sol[u] = s;
            for (auto it = ld.lines[i].rbegin(); it != ld.lines[i].rend(); ++it) {
              int v = *it;
              sol[v] = ld.out[v] ? par_ch[v][sol[ld.by_id.at(ld.out[v]).v]] : (int)(best_it - root.begin());
            }
          }
        }
      }
    }
    for (int j = 0; j < m; j++)
      for (int s = 0; s < T; s++) {
        auto& opt = options[j][s];
        if (opt.empty()) continue;
        std::sort(opt.begin(), opt.end(), [](auto& a, auto& b) { return a.gain > b.gain; });
        std::vector<char> block(m, 0);
        i64 gain = -cost[j][s];
        std::vector<int> svec(n + 1, 0);
        for (int u : ld.lines[j]) svec[u] = s;
        int num = 0;
        for (auto& mv : opt) {
          if (block[mv.line]) continue;
          gain += mv.gain;
          num++;
          for (int nb : ld.adj_line[mv.line]) block[nb] = 1;
          block[mv.line] = 1;
          for (size_t k = 0; k < mv.shifts.size(); k++) svec[ld.lines[mv.line][k]] = mv.shifts[k];
        }
        if (gain > maxgain) {
          maxgain = gain;
          sol = std::move(svec);
          used = num;
        }
      }
    if (maxgain <= 0) break;
    std::vector<int> y = x;
    for (auto& a : I.arcs) y[a.id] = (x[a.id] + T + sol[a.v] - sol[a.u]) % T;
    assert(is_slack_feasible(I, y));
    assert(slack_obj(I, y) + maxgain == slack_obj(I, x));
    x.swap(y);
    total_gain += maxgain;
    i64 cl_g = fixed_winding_closure(I, ld, x);
    total_gain += cl_g;
    if (verbose) {
      printf("  [star] r=%d leaves=%d star_gain=%lld closure_gain=%lld UB=%lld\n",
             rnd, used, (long long)maxgain, (long long)cl_g, (long long)slack_obj(I, x));
      fflush(stdout);
    }
  }
  return total_gain;
}

static void save_sol(const Inst& I, const std::vector<int>& x, const char* path) {
  std::string tmp = std::string(path) + ".tmp";
  FILE* fo = fopen(tmp.c_str(), "w");
  if (!fo) {
    fprintf(stderr, "Cannot write %s\n", path);
    exit(1);
  }
  for (auto& a : I.arcs) fprintf(fo, "%d; %d\n", a.id, a.L + x[a.id]);
  fclose(fo);
  rename(tmp.c_str(), path);
}

int main(int ac, char** av) {
  if (ac < 3) {
    fprintf(stderr, "Usage: %s INSTANCE.txt OUT_SOL [options]\n", av[0]);
    return 1;
  }
  const char* inst_path = av[1];
  const char* out_path = av[2];
  double tl = 900, stage1_frac = 0.8, T0 = 2.5, T1 = 0.15;
  int nt = 2, P = 2, seed = 1;
  std::string init_sol;
  for (int i = 3; i < ac; i++) {
    std::string k = av[i];
    auto need = [&]() {
      if (++i >= ac) {
        fprintf(stderr, "Missing value for %s\n", k.c_str());
        exit(1);
      }
      return av[i];
    };
    if (k == "--time") tl = atof(need());
    else if (k == "--threads") nt = atoi(need());
    else if (k == "--stage1-frac") stage1_frac = atof(need());
    else if (k == "--chains") P = atoi(need());
    else if (k == "--T0") T0 = atof(need());
    else if (k == "--T1") T1 = atof(need());
    else if (k == "--seed") seed = atoi(need());
    else if (k == "--init-sol") init_sol = need();
    else {
      fprintf(stderr, "Unknown option: %s\n", k.c_str());
      return 1;
    }
  }

  double t0 = now();
  Inst I;
  I.load(inst_path);
  int max_id = 0;
  for (auto& a : I.arcs) max_id = std::max(max_id, a.id);
  double ws = 0;
  for (auto& a : I.arcs) ws += a.W;
  double avgW = ws / std::max<size_t>(1, I.arcs.size());
  const i64 PEN = (i64)(std::max(1.0, avgW) * 3000);

  std::vector<int> best_x(max_id + 1, 0);
  i64 best_ub = (1LL << 62);
  bool have_feasible = false;

  if (!init_sol.empty()) {
    FILE* sf = fopen(init_sol.c_str(), "r");
    if (!sf) {
      fprintf(stderr, "Cannot open --init-sol %s\n", init_sol.c_str());
      return 1;
    }
    std::unordered_map<int, int> dm;
    int aid, du;
    while (fscanf(sf, "%d; %d", &aid, &du) == 2) dm[aid] = du;
    fclose(sf);
    for (auto& a : I.arcs) {
      int du2 = dm.at(a.id);
      if (du2 < a.L || du2 > a.U) {
        fprintf(stderr, "init-sol infeasible at arc %d\n", a.id);
        return 1;
      }
      best_x[a.id] = du2 - a.L;
    }
    best_ub = slack_obj(I, best_x);
    have_feasible = true;
    printf("prim_v2 loaded init-sol UB=%lld t=%.2f\n", (long long)best_ub, now() - t0);
  } else {
    Inst Ir = I;
    Ir.reduce();
    std::map<int, int> id;
    std::vector<int> nm;
    for (auto& k : Ir.adj) {
      int q = (int)id.size();
      id[k.first] = q;
      nm.push_back(k.first);
    }
    Gr g;
    g.n = (int)nm.size();
    for (auto& k : Ir.adj)
      for (auto& f : k.second)
        if (k.first < f.first) {
          g.E.push_back({id[k.first], id[f.first]});
          K z;
          for (int r = 0; r < T; r++) z.d[0][r] = (float)(std::min(f.second[r], PEN) / std::max(1.0, avgW));
          g.Q.push_back(z);
        }
    g.fin();
    std::vector<int> gp(g.n, 0);
    if (g.n > 0 && !g.E.empty()) {
      double t_s1 = tl * stage1_frac;
      double slice = t_s1 * nt / std::max(1, P);
      std::mutex mu;
      std::vector<std::pair<double, std::vector<int>>> pool;
      std::atomic<int> kk{0};
      auto work = [&](int th) {
        Rng rg(seed * 1000 + th);
        for (;;) {
          int i = kk++;
          if (i >= P) break;
          double left = t_s1 - (now() - t0);
          if (left < 0.2) break;
          std::vector<int> p(g.n);
          for (auto& x : p) x = rg() % T;
          double c = anneal(g, p, T0, T1, std::min(slice, left), rg, true);
          std::lock_guard<std::mutex> l(mu);
          pool.push_back({c, p});
          printf("[stage1] chain %d UB_est=%.0f t=%.1f\n", i, c * avgW + (double)Ir.cst, now() - t0);
          fflush(stdout);
        }
      };
      std::vector<std::thread> ths;
      for (int i = 0; i < nt; i++) ths.emplace_back(work, i);
      for (auto& th : ths) th.join();
      if (pool.empty()) {
        fprintf(stderr, "Stage 1 produced no solutions\n");
        return 1;
      }
      gp = std::min_element(pool.begin(), pool.end())->second;
    }
    std::map<int, int> pi_m;
    for (int i = 0; i < g.n; i++) pi_m[nm[i]] = gp[i];
    for (int i = (int)Ir.ops.size() - 1; i >= 0; i--) {
      auto& o = Ir.ops[i];
      auto& f = Ir.opf[i];
      if (o.k == 'C') {
        pi_m[o.n] = (pi_m[o.a] + o.s) % T;
        continue;
      }
      int bx = 0;
      i64 bc = INF * 4;
      for (int x = 0; x < T; x++) {
        i64 c = 0;
        if (o.a) c += f[0][(pi_m[o.a] - x + T) % T];
        if (o.b) c += f[1][(pi_m[o.b] - x + T) % T];
        if (c < bc) {
          bc = c;
          bx = x;
        }
      }
      pi_m[o.n] = bx;
    }
    int inf = 0;
    for (auto& a : I.arcs) {
      int d = ((pi_m[a.v] - pi_m[a.u] - a.L) % T + T) % T;
      if (a.L + d > a.U) inf++;
      best_x[a.id] = d;
    }
    best_ub = slack_obj(I, best_x);
    have_feasible = (inf == 0);
    printf("[stage1] best UB=%lld infeasible=%d t=%.2f\n", (long long)best_ub, inf, now() - t0);
    fflush(stdout);
  }

  if (!have_feasible) {
    save_sol(I, best_x, out_path);
    fprintf(stderr, "Stage 1 infeasible, saved raw output\n");
    return 1;
  }
  save_sol(I, best_x, out_path);

  LineDecomp ld = detect_lines(I);
  if (!ld.valid) {
    printf("[stage2] narrow arcs do not form directed trees; keeping stage1 UB=%lld\n", (long long)best_ub);
    printf("FINAL_UB %lld out=%s t=%.2f\n", (long long)best_ub, out_path, now() - t0);
    return 0;
  }
  printf("[stage2] detected %zu directed tree lines, starting closure + star DP\n", ld.lines.size());
  fflush(stdout);

  std::vector<int> cur_x = best_x;
  i64 cg = fixed_winding_closure(I, ld, cur_x);
  i64 sg = star_dp_descent(I, ld, cur_x, t0 + tl, true);
  best_x = cur_x;
  best_ub = slack_obj(I, best_x);
  save_sol(I, best_x, out_path);
  printf("[stage2] after closure(%lld)+star(%lld): UB=%lld t=%.2f\n",
         (long long)cg, (long long)sg, (long long)best_ub, now() - t0);
  printf("FINAL_UB %lld out=%s t=%.2f\n", (long long)best_ub, out_path, now() - t0);
  fflush(stdout);
  return 0;
}
