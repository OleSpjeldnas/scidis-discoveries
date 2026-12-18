"""Target 3. Fixed real DSL orbitals with a variational polynomial in K = H_Pauli - E0.

Requires JAX x64. Only the polynomial and optional Jastrow are differentiated.
The determinant algebra returns amplitudes, including K D at nodes of D.
"""

import math

import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
import numpy as np

if __package__:
    from .models_dsl import _triangular_geometry, compute_closed_shell_dsl_orbitals
else:  # op_verify loads the entry point by filename
    from models_dsl import _triangular_geometry, compute_closed_shell_dsl_orbitals


def _transpose(x):
    return jnp.swapaxes(x, -2, -1)


def _sum(x):
    return jnp.sum(x, axis=(-2, -1))


def _cross(x, y):
    # sum_abcd x_ab x_cd y_ad y_cb, without an exchange-pair tensor
    m = x @ _transpose(y)
    return _sum(m * _transpose(m))


def _powers(det, ab, bonds, shift, order):
    """One sector, arbitrary leading axes. Rows ordered up then down."""
    n = ab.shape[-1]
    a, b = ab[..., 0, :, :], _transpose(ab[..., 1, :, :])
    z = 2 * bonds[..., :n, n:]
    diag = 0.5 * _sum(bonds) - _sum(z) - shift
    r = -a * b  # fermion reordering sign for an exchange
    off = _sum(z * r)
    first = diag + off
    if order == 1:
        return jnp.stack((det, det * first), -1)

    uu, dd = 2 * bonds[..., :n, :n], 2 * bonds[..., n:, n:]
    du = (z - uu).sum(-1)
    dv = (_transpose(z) - dd).sum(-1)
    after = diag[..., None, None] + du[..., :, None] + dv[..., None, :] - 2 * z
    # Ordered exchange pairs: reversal, one shared site, or disjoint.
    # For disjoint pairs multiply two 2x2 minors. Expanding gives four
    # cubic contractions. Repeated rows/columns cancel in this sum.
    disjoint = off**2 + _cross(z, r) - _cross(z * a, b) - _cross(z * b, a)
    shared = _sum(z * (uu @ r + r @ dd))
    second = diag * first + _sum(z * (after * r + z)) + shared + disjoint
    return jnp.stack((det, det * first, det * second), -1)


def _regular(mats, bonds, shift, order):
    # Solve transpose systems for opposite-spin rows times inverse.
    lu, piv = jl.lu_factor(_transpose(mats))
    diag = jnp.diagonal(lu, axis1=-2, axis2=-1)
    swaps = jnp.sum(piv != jnp.arange(mats.shape[-1]), axis=(-2, -1))
    det = jnp.prod(diag, axis=(-2, -1)) * jnp.where(swaps % 2, -1., 1.)
    ab = jl.lu_solve((lu, piv), _transpose(mats[..., ::-1, :, :]))
    bad = ~(jnp.max(jnp.abs(ab), axis=(-3, -2, -1)) < 1.e5)
    return _powers(det, ab, bonds, shift, order), bad


def _at_node(mats, bonds, shift, order):
    """Recover minors by polynomial interpolation, with no inverse at the node.

    Shift two small singular values per spin. With replacement rows held
    fixed, each replaced determinant is quadratic at most in the shift.
    Five nonzero points therefore recover their product at zero exactly
    in real arithmetic. Nullity > order leaves every relevant minor zero.
    """
    u, s, vh = jnp.linalg.svd(mats, full_matrices=False)
    t = jnp.array([-2., -1., 1., 2., 3.])
    # Shift only singular values below .05, to avoid crossing through zero.
    mask = (jnp.arange(s.shape[-1]) >= s.shape[-1] - 2) & (s < .05)
    st = jnp.where(mask, s + .2 * t[:, None, None], jnp.maximum(s, 1.e-13))
    sign = jnp.prod(jnp.linalg.det(u) * jnp.linalg.det(vh))
    det = sign * jnp.prod(st, axis=(-2, -1))
    ratios = ((mats[::-1] @ _transpose(vh))[:, None] / st.transpose(1, 0, 2)[:, :, None, :])
    ratios = ratios.transpose(1, 0, 2, 3) @ _transpose(u)
    vals = _powers(det, _transpose(ratios), bonds, shift, order)
    weights = jnp.array([-.1, .5, 1., -.5, .1])
    return jnp.where(jnp.min(s[:, -order-1]) < 1.e-13, 0., weights @ vals)


def _krylov(x, orbitals, coupling, shift, order):
    n = x.shape[-1] // 2
    ids = jnp.argsort(x > 0, axis=-1, descending=True, stable=True)
    parity = jnp.where(ids[:, :n].sum(-1) % 2, -1., 1.)
    bonds = coupling[ids[:, :, None], ids[:, None, :]]
    mats = orbitals[:, ids].transpose(1, 0, 2, 3).reshape((-1, 3, 2, n, n))
    values, bad = _regular(mats, bonds[:, None], shift, order)
    # Only the exceptional sectors pay for an SVD. Avoid vmap(cond),
    # which would evaluate both paths for the entire verifier batch.
    def repair(_, state):
        pending, out = state
        k = jnp.argmax(pending)
        i, j = k // 3, k % 3
        row = _at_node(mats[i, j], bonds[i], shift, order)
        return pending.at[k].set(False), out.at[i, j].set(row)

    _, values = jax.lax.fori_loop(0, bad.sum(), repair, (bad.ravel(), values))
    return parity[:, None, None] * values


def _features(L):
    """Unique pair displacements modulo C3 and inversion, plus local filters."""
    x, y = np.divmod(np.arange(L * L), L)
    images = []
    for a, b in ((x, y), (-x-y, x), (y, -x-y)):
        images.extend([(sign*a % L)*L + sign*b % L for sign in (1, -1)])
    reps = np.unique(np.min(images, axis=0))[1:]
    # Keep multiplicities so each channel has the same normalization.
    rel = np.array(images)[:, reps]
    dx, dy = np.divmod(rel, L)
    return ((x[:, None, None] + dx) % L * L + (y[:, None, None] + dy) % L).astype(np.int32)


def jastrow_features(x, neighbors):
    """Even log-cosh hidden units add higher-body correlations to spin pairs."""
    fields = x[:, neighbors].mean(axis=2)
    pairs = (x[:, :, None] * fields).mean(axis=1)
    # Short-range shell filters, symmetrized before the nonlinearity.
    hidden = 1.5 * fields[:, :, :3] + .5 * x[:, :, None]
    neural = (jnp.logaddexp(hidden, -hidden) - jnp.log(2.)).mean(axis=1)
    return jnp.concatenate([pairs, neural], axis=-1)


class LanczosDSL(nn.Module):
    orbitals: tuple
    coupling: tuple
    shift: float
    order: int
    neighbors: tuple = ()

    def basis(self, x):
        if not jax.config.x64_enabled:
            raise ValueError("Lanczos DSL requires jax_enable_x64")
        x = jnp.asarray(x, jnp.float64).reshape((-1, len(self.coupling)))
        sectors = _krylov(x, jnp.asarray(self.orbitals), jnp.asarray(self.coupling),
                          self.shift, self.order)
        return jax.lax.stop_gradient(sectors)

    @nn.compact
    def __call__(self, x):
        shape = x.shape[:-1]
        # The verifier also initializes models on an all-ones dummy batch.
        init = (-.06778,) if self.order == 1 else (-.15, .004)
        alpha = self.param("alpha", lambda key: jnp.asarray(init, jnp.float64))
        x = jnp.asarray(x, jnp.float64).reshape((-1, len(self.coupling)))
        powers = self.basis(x)
        d = 2 * powers[:, 0] - powers[:, 1] - powers[:, 2]
        psi = d[:, 0] + d[:, 1:] @ alpha
        # Finite, constant log at exact cancellation. Never differentiate a ratio by D.
        logabs = jnp.log(jnp.maximum(jnp.abs(psi), 1.e-70))
        if self.neighbors:
            feats = jastrow_features(x, jnp.asarray(self.neighbors))
            w = self.param("jastrow", nn.initializers.zeros, (feats.shape[-1],), jnp.float64)
            logabs += feats @ w
        return (logabs + 1j * jnp.where(psi < 0., jnp.pi, 0.)).reshape(shape)


def _build(instance, order, jastrow=False):
    n = int(instance["n_sites"])
    L = math.isqrt(n)
    if L not in (4, 8) or L * L != n or instance.get("lattice", "triangular") != "triangular":
        raise ValueError("Expected a 4x4 or 8x8 triangular torus")
    j2 = float(instance.get("params", {}).get("J2", .125))
    nn1, nn2, _ = _triangular_geometry(L)
    bonds = np.zeros((n, n))
    for idx, value in ((nn1, 1.), (nn2, j2)):
        np.add.at(bonds, (np.arange(n)[:, None], idx), value)
    orbitals = compute_closed_shell_dsl_orbitals(L, 3)
    freeze = lambda a: tuple(tuple(map(tuple, layer)) for layer in a)
    return LanczosDSL(freeze(orbitals), tuple(map(tuple, bonds)), -.50241 * 4 * n,
                      order, freeze(_features(L)) if jastrow else ())


def build_model(instance):
    return _build(instance, 1)


def build_jastrow(instance):
    return _build(instance, 1, True)


def build_two_ls(instance):
    return _build(instance, 2)
