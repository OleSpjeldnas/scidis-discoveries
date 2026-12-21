"""Frozen Gen-3 projected Jastrow pair state, batched double precision.

The two archives differ only in the number of projected images. Physical
inputs are balanced +/-1 spins. Only the final linear readout is mutable.
"""

import flax.linen as nn
import jax
import jax.numpy as j
from jax import lax

LIMIT = 300.0


def partition(mask):
    """Stable true-first permutation and inverse, on a single bit."""
    ix = j.arange(mask.size, dtype=j.int32)
    rank = j.cumsum(mask, dtype=j.int32)
    pos = j.where(mask, rank - 1, ix - rank + rank[-1])
    return j.zeros_like(ix).at[pos].set(ix, unique_indices=True), pos


def take(x, i):
    # All indices are nonnegative and in range by construction.
    return j.take(x, i, mode="clip")


def disjoint(x, site, v, planes, rat, a, corr):
    """Weighted trace over unordered, disjoint pairs of active bonds."""
    i, k = v["edges"].T
    ok = x[i] != x[k]
    # Four opposite edges per tetrahedron at most. Keep padding last.
    e = partition(ok)[0][:96]
    positive = x[i[e]] > 0
    r = site[j.where(positive, k[e], i[e])] % 24
    s = site[j.where(positive, i[e], k[e])] % 24
    rs = r * 24 + s
    ratio, wt = take(rat, rs), take(a, rs)
    jc = take(corr, rs) * ok[e]
    diag = tuple(take(m, rs) for m in planes)
    p, q = v["pairs"].T
    rp, rq, sp, sq = take(r, p), take(r, q), take(s, p), take(s, q)
    pq, qp = rp * 24 + sq, rq * 24 + sp

    def product(idx, ij):
        # adj(T_ii) @ T_ij, with T_ij = [[L, S], [iv, R]] at (r_i, s_j).
        l, b, c, z = (take(m, ij) for m in planes)
        y, h, o, t = (take(m, idx) for m in diag)
        return t * l - h * c, t * b - h * z, y * c - o * l, y * z - o * b

    a0, b0, c0, d0 = product(p, pq)
    a1, b1, c1, d1 = product(q, qp)
    trace = a0 * a1 + b0 * c1 + c0 * b1 + d0 * d1
    minor = take(ratio, p) * take(ratio, q) + take(rat, pq) * take(rat, qp) - trace
    flip = (take(positive, p) != take(positive, q)).astype(j.int32)
    cross = take(v["cross"], (flip * 144 + take(e, p)) * 144 + take(e, q))
    both = (take(wt, p) + take(wt, q)) * take(jc, p) * take(jc, q) * cross * minor
    return j.where((rp != rq) & (sp != sq), both, 0.0).sum()


def chart(x, v, shift=0.0, field=None):
    """One image. vmap lifts LU, both triangular solves and all GEMMs."""
    f, w, A = v["f"], v["w"], v["exchange"]
    order, site = partition(x > 0)
    u, d = j.split(order, 2)
    lu, piv, perm = lax.linalg.lu(f[u[:, None], d] + shift)
    solve = lax.linalg.triangular_solve
    rhs = (perm[:, None] == j.arange(24, dtype=j.int32)).astype(j.float64)
    lower = solve(lu, rhs, left_side=True, lower=True, unit_diagonal=True)
    iv = solve(lu, lower, left_side=True, lower=False)
    sign = 1.0 - 2 * ((u.sum() + (piv != j.arange(24)).sum()) % 2)
    shifted = field is not None
    if not shifted:
        field = w @ x
    value = sign * j.prod(j.diag(lu)) * j.exp(0.5 * x @ field)
    L = f[d[:, None], d] @ iv
    B = f[u[:, None], u]
    R = -(iv @ B)
    S = f[d[:, None], u] - L @ B
    rat = L * R - iv * S
    corr = j.exp(2 * (field[d, None] - field[u]) - 4 * w[d[:, None], u])
    t = rat * corr
    g = v["bonds"][d[:, None], u]
    a = A[d[:, None], u]
    # Match the scalar continuation's reduction order on the original
    # 576-entry gather. Near nodes the five terms can nearly cancel.
    if shifted:
        weight = lax.reduce_window(a.ravel(), 0.0, lax.add, (32,), (32,), "VALID").sum()
    else:
        weight = a.sum()
    bias = v["offset"] - weight
    first = bias + (a * t).sum()
    kd = 240.5 + 2 * (g * (t - 1)).sum()
    uu, dd = A[u[:, None], u], A[d[:, None], d]
    after = bias + (a - uu).sum(0)[None, :] + (a - dd).sum(1)[:, None] - 2 * a
    common = weight + j.sum(t * (g * after + g @ uu + dd @ g))
    both = disjoint(x, site, v, (L, S, iv, R), rat, a, corr)
    second = (240.5 - 2 * g.sum()) * first + 2 * (common + both)
    return value * j.stack([j.asarray(1.0), kd, first, second]), ~(
        j.max(abs(iv)) < LIMIT
    )


def repair(x, v, field):
    # All occupied minors have degree <=4 in this shift. Keep the original
    # directions, abscissas and interpolation order, even for one tiny pivot.
    u, d = j.split(partition(x > 0)[0], 2)
    U, s, V = j.linalg.svd(v["f"][u[:, None], d], full_matrices=False)
    delta = (U[:, -4:] * (s[-4:] < 0.05)) @ V[-4:]
    samples = jax.vmap(lambda t: chart(x, v, delta * t, field)[0])(
        j.array([-0.4, -0.2, 0.2, 0.4, 0.6])
    )
    return j.where(s[-5] < 1.0e-13, 0.0, j.array([-0.1, 0.5, 1.0, -0.5, 0.1]) @ samples)


def batches(rows, v, tile, repair_tile, fast=False):
    # At B=4096 the entire four-image accelerator path is one batched LU.
    # Bound 4560-pair temporary arrays for larger verifier chunks. The
    # last slice clamps to n-width, so a short tail needs no padding.
    n = rows.shape[0]
    size = jax.core.min_dim(n, tile)
    regular = jax.vmap(chart, (0, None))

    def block(k, carry):
        batch = lax.dynamic_slice_in_dim(rows, k * tile, size)
        result = regular(batch, v)
        return tuple(
            lax.dynamic_update_slice_in_dim(dst, src, k * tile, 0)
            for dst, src in zip(carry, result)
        )

    if isinstance(n, int) and n <= tile:
        values, bad = regular(rows, v)
    else:
        init = (rows[:, :4] * 0.0, rows[:, 0] > 1.0)
        values, bad = lax.fori_loop(0, (n + tile - 1) // tile, block, init)
    if fast:
        return values, bad

    # No SVD or continuation for a clean batch. Pad the tail with copies of
    # the last flagged image, and drop the resulting out-of-bounds writes.
    width = jax.core.min_dim(n, repair_tile)
    count = bad.sum(dtype=j.int32)
    order = partition(bad)[0]

    def fix(k, out):
        pos = k * width + j.arange(width, dtype=j.int32)
        idx = order[j.minimum(pos, count - 1)]
        selected = rows[idx]
        # Batch the original matrix-vector products without replacing
        # them by a differently rounded matrix-matrix multiply.
        w = j.broadcast_to(v["w"], (width, 48, 48))
        field = lax.dot_general(w, selected, (((2,), (1,)), ((0,), (0,))))
        corrected = jax.vmap(repair, (0, None, 0))(selected, v, field)
        dest = j.where(pos < count, idx, n)
        return out.at[dest].set(corrected, mode="drop")

    return lax.fori_loop(0, (count + width - 1) // width, fix, values), bad


def accelerator(rows, v, fast=False):
    # Group 384 flagged images for long batches. Reduce tail work on
    # short calls by budgeting 32 slots for every 256 input images.
    width = jax.core.min_dim(384, 32 * ((rows.shape[0] + 255) // 256))
    return batches(rows, v, 16384, width, fast)


def evaluate(rows, v, fast=False):
    # Only tile sizes differ. Short CPU tiles keep the pair arrays in cache.
    return lax.platform_dependent(
        rows,
        v,
        cpu=lambda r, data: batches(r, data, 128, 32, fast),
        default=lambda r, data: accelerator(r, data, fast),
    )


class Wave(nn.Module):
    @nn.compact
    def __call__(self, x, debug=False, fast=False):
        v = self.get_variable("fixed", "data")
        weights = self.param("coeff", nn.initializers.ones, (4,), j.float64)
        spins = x.astype(j.float64).reshape(-1, 48)
        spins = spins * spins[:, :1]
        rows = spins[:, v["images"]].reshape(-1, 48)
        y, bad = evaluate(rows, v, fast)
        out = lax.stop_gradient(y.reshape(spins.shape[0], -1, 4).mean(1))
        amp = out @ weights
        if debug:
            return amp, bad.reshape(spins.shape[0], -1), out
        return (
            j.log(j.maximum(abs(amp), 1.0e-90)) + 1j * j.where(amp < 0, j.pi, 0.0)
        ).reshape(x.shape[:-1])


def build(instance):
    assert instance["instance_id"] == "Heisenberg/pyrochlore-2x2x3_48_P"
    return Wave()
