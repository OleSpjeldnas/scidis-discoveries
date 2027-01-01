// Exact integer-grid min-sum DP on a shift-invariant cluster of treewidth <= 3 over Z_60.
// Zero floating-point operations in DP, message updates, or objective evaluation.
#pragma once
#include "core.hpp"
#include <cassert>
#include <memory>
#include <mutex>

static constexpr i64 INF_DP = INF;             // 1LL << 50, matching core.hpp & checker_v2.py
static constexpr i64 M_LIM = 1500000000LL;     // 1.5e9, safely inside int32 [-2^31, 2^31-1]

struct VI {
  i64 a[T];
  i64& operator[](int i) { return a[i]; }
  const i64& operator[](int i) const { return a[i]; }
  void zero() { std::memset(a, 0, sizeof(a)); }
};

struct M2I {
  i64 a[T][T];
};

static inline i64 clamp_inf(i64 x) { return x >= INF_GUARD ? INF_DP : x; }

static inline VI rvi(const VI& g) {
  VI t;
  t[0] = g[0];
  for (int r = 1; r < T; r++) t[r] = g[T - r];
  return t;
}

static inline i64 mni(const VI& v) {
  i64 m = v[0];
  for (int r = 1; r < T; r++) m = std::min(m, v[r]);
  return m;
}

static inline void addto_i(VI& x, const VI& y) {
  for (int r = 0; r < T; r++) {
    i64 s = x[r] + y[r];
    x[r] = s >= INF_GUARD ? INF_DP : s;
  }
}

static inline void sub_i(VI& x, const VI& y) {
  for (int r = 0; r < T; r++) {
    if (x[r] >= INF_GUARD) x[r] = INF_DP;
    else x[r] -= y[r];
  }
}

// Exact min-plus convolution h[r] = min_s (f[s] + g[(r - s) mod T]).
static inline void cv_i(const VI& f, const VI& g, VI& h) {
  i64 D[2 * T];
  std::memcpy(D, g.a, sizeof(VI));
  std::memcpy(D + T, g.a, sizeof(VI));
  for (int r = 0; r < T; r++) h[r] = INF_DP;
  for (int s = 0; s < T; s++) {
    i64 a = f[s];
    if (a >= INF_GUARD) continue;
    const i64* q = D + T - s;
    for (int r = 0; r < T; r++) {
      i64 qv = q[r];
      if (qv >= INF_GUARD) continue;
      i64 v = a + qv;
      if (v < h[r]) h[r] = v;
    }
  }
}

struct EdgeI {
  int u, v;
  VI c_base;       // scaled base cost (INF_DP if forbidden, 0 for virtual chords)
  VI c;            // effective base cost = c_base - cut_contributions (INF_DP if forbidden)
  VI r;            // residual = c - sum_{copies} m (INF_DP if forbidden)
  std::array<bool, T> fin;
  bool real = true;
};

struct ClqI {
  int v = 0, s = 0;
  int S[3] = {0, 0, 0};
  std::vector<int> m[3];
  std::vector<int> cp[3], ct[3];
  VI h[3];
  std::unique_ptr<M2I> t[3], mu3;
  VI mu2;
  bool ht[3] = {false, false, false};
};

struct CluI {
  std::vector<int> e;
  std::vector<VI> m;
  std::vector<int> ord;
  std::vector<ClqI> Q;
  std::vector<char> fwd;
  int n3 = 0;
};

static bool build_i(const std::vector<EdgeI>& E, const std::vector<int>& es, int wid, CluI* c) {
  static thread_local std::unordered_map<int, int> id;
  id.clear();
  std::vector<std::vector<int>> A;
  std::vector<int> nm;
  auto gi = [&](int x) {
    auto it = id.find(x);
    if (it != id.end()) return it->second;
    int q = (int)nm.size();
    id[x] = q;
    nm.push_back(x);
    A.emplace_back();
    return q;
  };
  std::vector<std::pair<int, int>> ep;
  ep.reserve(es.size());
  for (int e : es) {
    int a = gi(E[e].u), b = gi(E[e].v);
    A[a].push_back(b);
    A[b].push_back(a);
    ep.push_back({a, b});
  }
  int n = (int)nm.size(), left = n;
  std::vector<int> pos(n, -1);
  std::vector<std::vector<int>> st(wid + 1);
  for (int i = 0; i < n; i++)
    if ((int)A[i].size() <= wid) st[A[i].size()].push_back(i);
  std::vector<int> order;
  order.reserve(n);
  std::vector<std::array<int, 4>> sep;
  sep.reserve(n);
  for (;;) {
    int v = -1;
    for (int d = 0; d <= wid && v < 0; d++) {
      while (!st[d].empty()) {
        int x = st[d].back();
        st[d].pop_back();
        if (pos[x] < 0 && (int)A[x].size() == d) {
          v = x;
          break;
        }
      }
    }
    if (v < 0) break;
    pos[v] = (int)order.size();
    order.push_back(v);
    left--;
    std::array<int, 4> s{(int)A[v].size(), -1, -1, -1};
    for (size_t i = 0; i < A[v].size(); i++) s[i + 1] = A[v][i];
    sep.push_back(s);
    for (int a : A[v]) {
      auto& L = A[a];
      L.erase(std::find(L.begin(), L.end(), v));
    }
    for (size_t i = 0; i < A[v].size(); i++)
      for (size_t j = i + 1; j < A[v].size(); j++) {
        int a = A[v][i], b = A[v][j];
        if (std::find(A[a].begin(), A[a].end(), b) == A[a].end()) {
          A[a].push_back(b);
          A[b].push_back(a);
        }
      }
    for (int a : A[v])
      if ((int)A[a].size() <= wid) st[A[a].size()].push_back(a);
  }
  if (left) return false;
  if (!c) return true;
  c->Q.clear();
  c->Q.resize(n);
  c->ord.clear();
  c->ord.reserve(n);
  for (int i = 0; i < n; i++) c->ord.push_back(nm[order[i]]);
  c->fwd.assign(es.size(), 0);
  c->n3 = 0;
  for (int i = 0; i < n; i++) {
    ClqI& q = c->Q[i];
    q.s = sep[i][0];
    int s[3];
    for (int j = 0; j < q.s; j++) s[j] = pos[sep[i][j + 1]];
    std::sort(s, s + q.s);
    for (int j = 0; j < q.s; j++) q.S[j] = s[j];
    q.v = i;
    for (int j = 0; j < 3; j++) q.ht[j] = false;
    if (q.s == 3) c->n3++;
  }
  auto fp = [&](ClqI& q, int w) {
    for (int j = 0; j < q.s; j++)
      if (q.S[j] == w) return j;
    abort();
  };
  for (size_t i = 0; i < es.size(); i++) {
    int a = pos[ep[i].first], b = pos[ep[i].second];
    int lo = std::min(a, b);
    ClqI& q = c->Q[lo];
    q.m[fp(q, std::max(a, b))].push_back((int)i);
    c->fwd[i] = (a == lo);
  }
  for (int i = 0; i < n; i++) {
    ClqI& q = c->Q[i];
    if (q.s == 2) {
      ClqI& p = c->Q[q.S[0]];
      p.cp[fp(p, q.S[1])].push_back(i);
    }
    if (q.s == 3) {
      ClqI& p = c->Q[q.S[0]];
      int x = fp(p, q.S[1]), y = fp(p, q.S[2]);
      int k = x == 0 ? (y == 1 ? 0 : 1) : 2;
      p.ct[k].push_back(i);
      p.ht[k] = true;
    }
  }
  return true;
}

struct WorkI {
  std::vector<std::unique_ptr<M2I>> pool;
  std::unique_ptr<M2I> get() {
    if (pool.empty()) return std::make_unique<M2I>();
    auto p = std::move(pool.back());
    pool.pop_back();
    return p;
  }
  void put(std::unique_ptr<M2I>& p) {
    if (p) pool.push_back(std::move(p));
  }
};

struct PotI {
  const VI* h[3];
  const M2I* t[3];
  const M2I* w;
};

template <class F>
static inline void rows_i(const PotI& P, F f) {
  alignas(16) i64 vec0[T], vec[T];
  for (int y0 = 0; y0 < T; y0++) {
    for (int k = 0; k < T; k++) {
      i64 v = (P.h[2] ? (*P.h[2])[k] : 0) + (P.t[1] ? P.t[1]->a[y0][k] : 0);
      vec0[k] = clamp_inf(v);
    }
    for (int y1 = 0; y1 < T; y1++) {
      i64 b = (P.h[0] ? (*P.h[0])[y0] : 0) + (P.h[1] ? (*P.h[1])[y1] : 0) + (P.t[0] ? P.t[0]->a[y0][y1] : 0);
      b = clamp_inf(b);
      if (P.t[2]) {
        const i64* g = P.t[2]->a[y1];
        for (int k = 0; k < T; k++) vec[k] = clamp_inf(vec0[k] + g[k]);
      } else {
        std::memcpy(vec, vec0, sizeof(vec));
      }
      if (P.w) {
        const i64* g = P.w->a[(y1 - y0 + T) % T];
        int s = y0;
        for (int k = 0; k < s; k++) vec[k] = clamp_inf(vec[k] + g[k - s + T]);
        for (int k = s; k < T; k++) vec[k] = clamp_inf(vec[k] + g[k - s]);
      }
      f(y0, y1, b, vec);
    }
  }
}

static void marg1_i(const PotI& P, int i, VI& o) {
  VI b;
  for (int r = 0; r < T; r++) b[r] = INF_DP;
  rows_i(P, [&](int y0, int y1, i64 c, const i64* v) {
    if (c >= INF_GUARD) return;
    if (i == 2) {
      for (int k = 0; k < T; k++)
        if (v[k] < INF_GUARD) b[k] = std::min(b[k], c + v[k]);
    } else {
      i64 m = INF_DP;
      for (int k = 0; k < T; k++) m = std::min(m, v[k]);
      if (m < INF_GUARD) {
        int j = i ? y1 : y0;
        b[j] = std::min(b[j], c + m);
      }
    }
  });
  for (int r = 0; r < T; r++) o[r] = clamp_inf(b[r]);
}

static void marg2_i(const PotI& P, int k, M2I& o) {
  for (auto& r : o.a)
    for (i64& x : r) x = INF_DP;
  rows_i(P, [&](int y0, int y1, i64 c, const i64* v) {
    if (c >= INF_GUARD) return;
    if (k == 0) {
      i64 m = INF_DP;
      for (int q = 0; q < T; q++) m = std::min(m, v[q]);
      if (m < INF_GUARD) o.a[y0][y1] = clamp_inf(c + m);
    } else if (k < 3) {
      i64* z = k == 1 ? o.a[y0] : o.a[y1];
      for (int q = 0; q < T; q++)
        if (v[q] < INF_GUARD) z[q] = std::min(z[q], c + v[q]);
    } else {
      i64* z = o.a[(y1 - y0 + T) % T];
      for (int q = 0; q < y0; q++)
        if (v[q] < INF_GUARD) z[q - y0 + T] = std::min(z[q - y0 + T], c + v[q]);
      for (int q = y0; q < T; q++)
        if (v[q] < INF_GUARD) z[q - y0] = std::min(z[q - y0], c + v[q]);
    }
  });
}

static void two_i(const VI* h0, const VI* h1, const M2I* t, const VI* w, int k, VI& o, M2I* O) {
  if (k == 3) {
    for (int i = 0; i < T; i++)
      for (int j = 0; j < T; j++) {
        i64 v = (*h0)[i] + (*h1)[j] + (w ? (*w)[(j - i + T) % T] : 0);
        O->a[i][j] = clamp_inf(v);
      }
    return;
  }
  if (!t) {
    if (k == 2) cv_i(rvi(*h0), *h1, o);
    else if (k == 0) cv_i(*h1, rvi(*w), o);
    else cv_i(*h0, *w, o);
    return;
  }
  VI b;
  for (int r = 0; r < T; r++) b[r] = INF_DP;
  for (int i = 0; i < T; i++)
    for (int j = 0; j < T; j++) {
      int d = j - i < 0 ? j - i + T : j - i;
      i64 x = t->a[i][j] + (k == 0 ? 0 : (*h0)[i]) + (k == 1 ? 0 : (*h1)[j]) + (k == 2 ? 0 : (*w)[d]);
      if (x < INF_GUARD) {
        int q = k == 0 ? i : k == 1 ? j : d;
        b[q] = std::min(b[q], x);
      }
    }
  for (int r = 0; r < T; r++) o[r] = clamp_inf(b[r]);
}

static void cliqueUp_i(CluI& c, int i) {
  ClqI& q = c.Q[i];
  const M2I* t[3];
  for (int k = 0; k < 3; k++) t[k] = q.ht[k] ? q.t[k].get() : nullptr;
  if (q.s == 2) two_i(&q.h[0], &q.h[1], t[0], nullptr, 2, q.mu2, nullptr);
  else if (q.s == 3) {
    PotI P{{&q.h[0], &q.h[1], &q.h[2]}, {t[0], t[1], t[2]}, nullptr};
    marg2_i(P, 3, *q.mu3);
  }
}

static inline void addm_i(M2I& x, const M2I& y, i64 s) {
  i64* a = &x.a[0][0];
  const i64* b = &y.a[0][0];
  for (int i = 0; i < T * T; i++) {
    if (s > 0) a[i] = clamp_inf(a[i] + b[i]);
    else if (a[i] < INF_GUARD) a[i] -= b[i];
  }
}

// Upward pass; message values for forbidden residues of edge e are replaced by INF_DP when forbid_support is true.
static i64 up_i(CluI& c, WorkI& W, const std::vector<EdgeI>& E, bool forbid_support = true) {
  i64 root = 0;
  for (auto& q : c.Q) {
    for (int j = 0; j < q.s; j++) {
      q.h[j].zero();
      for (int m : q.m[j]) {
        int eid = c.e[m];
        VI tv = c.m[m];
        if (forbid_support) {
          for (int r = 0; r < T; r++)
            if (!E[eid].fin[r]) tv[r] = INF_DP;
        }
        addto_i(q.h[j], c.fwd[m] ? tv : rvi(tv));
      }
      for (int k : q.cp[j]) addto_i(q.h[j], c.Q[k].mu2);
    }
    for (int k = 0; k < 3; k++)
      if (q.ht[k]) {
        if (!q.t[k]) q.t[k] = W.get();
        std::memset(q.t[k].get(), 0, sizeof(M2I));
        for (int x : q.ct[k]) addm_i(*q.t[k], *c.Q[x].mu3, 1);
      }
    if (q.s == 3 && !q.mu3) q.mu3 = W.get();
    if (q.s == 1) {
      i64 mv = mni(q.h[0]);
      if (mv >= INF_GUARD) return INF_DP;
      root += mv;
    } else if (q.s >= 2) {
      cliqueUp_i(c, (int)(&q - &c.Q[0]));
    }
  }
  return root;
}

static void release_i(CluI& c, WorkI& W) {
  for (auto& q : c.Q) {
    W.put(q.mu3);
    for (auto& t : q.t) W.put(t);
  }
}

template <class F>
static void down_i(CluI& c, int i, const VI* w2, const M2I* w3, WorkI& W, const std::vector<EdgeI>& E, F& edge) {
  ClqI& q = c.Q[i];
  for (int j = 0; j < q.s; j++) {
    if (q.m[j].empty() && q.cp[j].empty()) continue;
    VI o;
    const M2I* t[3];
    for (int k = 0; k < 3; k++) t[k] = q.ht[k] ? q.t[k].get() : nullptr;
    if (q.s == 1) o.zero();
    else if (q.s == 2) two_i(&q.h[0], &q.h[1], t[0], w2, j, o, nullptr);
    else {
      PotI P{{&q.h[0], &q.h[1], &q.h[2]}, {t[0], t[1], t[2]}, w3};
      P.h[j] = nullptr;
      marg1_i(P, j, o);
    }
    auto build_hj_excl = [&](int skip_m, int skip_cp) {
      VI h_excl;
      h_excl.zero();
      for (int m2 : q.m[j]) {
        if (m2 == skip_m) continue;
        int e2 = c.e[m2];
        VI tv = c.m[m2];
        for (int r = 0; r < T; r++)
          if (!E[e2].fin[r]) tv[r] = INF_DP;
        addto_i(h_excl, c.fwd[m2] ? tv : rvi(tv));
      }
      for (int x2 : q.cp[j]) {
        if (x2 == skip_cp) continue;
        addto_i(h_excl, c.Q[x2].mu2);
      }
      return h_excl;
    };
    for (int m : q.m[j]) {
      bool f = c.fwd[m];
      VI h_excl = build_hj_excl(m, -1);
      VI O = o;
      addto_i(O, h_excl);
      if (!f) O = rvi(O);
      (void)edge(m, O);
      q.h[j] = build_hj_excl(-1, -1);
    }
    for (int x : q.cp[j]) {
      VI h_excl = build_hj_excl(-1, x);
      VI ww = o;
      addto_i(ww, h_excl);
      down_i(c, x, &ww, nullptr, W, E, edge);
      cliqueUp_i(c, x);
      q.h[j] = build_hj_excl(-1, -1);
    }
  }
  for (int k = 0; k < 3; k++)
    if (q.ht[k]) {
      auto O = W.get();
      if (q.s == 2) two_i(&q.h[0], &q.h[1], nullptr, w2, 3, q.mu2, O.get());
      else {
        PotI P{{&q.h[0], &q.h[1], &q.h[2]},
               {q.ht[0] ? q.t[0].get() : nullptr, q.ht[1] ? q.t[1].get() : nullptr, q.ht[2] ? q.t[2].get() : nullptr},
               w3};
        P.t[k] = nullptr;
        marg2_i(P, k, *O);
      }
      for (int x : q.ct[k]) {
        auto t_excl = W.get();
        std::memset(t_excl.get(), 0, sizeof(M2I));
        for (int x2 : q.ct[k]) {
          if (x2 == x) continue;
          addm_i(*t_excl, *c.Q[x2].mu3, 1);
        }
        auto ww = W.get();
        *ww = *O;
        addm_i(*ww, *t_excl, 1);
        down_i(c, x, nullptr, ww.get(), W, E, edge);
        W.put(ww);
        W.put(t_excl);
        cliqueUp_i(c, x);
        std::memset(q.t[k].get(), 0, sizeof(M2I));
        for (int x2 : q.ct[k]) addm_i(*q.t[k], *c.Q[x2].mu3, 1);
      }
      W.put(O);
    }
}
