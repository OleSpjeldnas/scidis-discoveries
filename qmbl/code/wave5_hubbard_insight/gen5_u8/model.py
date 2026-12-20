"""Nonlinearly reanchored orbital, spin-exchange and charge-conditioned amplitudes at U/t=8."""
from pathlib import Path
import sys

import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
import numpy as np
from jax.flatten_util import ravel_pytree

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'gen4'))
import onsite
from models_hubbard_lanczos_v3 import _dh


def make_variables(base, w, mean):
    """Store the anchor as immutable state, with only linear weights in params."""
    n = len(w)
    return {'anchor': {'stack': base, 'mean': np.asarray(mean[:n])},
            'params': {'orbital': np.asarray(w[:345]), 'response': np.asarray(w[345:n]).reshape(2, 10, 15)}}


def fields(model, p, x, swap):
    rel = jnp.asarray(model.spec['rel_idx'])
    shell = jnp.asarray(model.spec['shell_of'])[rel]
    nn1 = jnp.asarray(model.spec['nn'])
    def field(key):
        return jnp.pad(p[key], (0, 1))[shell]
    vn, vs = field('v_nn_shell'), field('v_ss_shell')

    def exponent(row):
        y = row.reshape(2, 64)
        q, m = y.sum(0) - .875, y[0] - y[1]
        cost, _ = _dh(y, nn1, p['g_dh'])
        return (.5 * (q @ (vn @ q) + m @ (vs @ m))
                - p['g_gutzwiller'][0]*(y[0] @ y[1]) - cost)

    left, right, f = model.apply({'params': p}, x, swap=swap, mode='banks')
    return left, right, f[0], jax.vmap(exponent)(x)


def branch(l, r, dl, dr, f, df, tables, weights, c, density, mag, doub, hol):
    # M=LFR^T. Reuse the unfiltered contractions for all three determinant
    # derivatives. This also avoids dividing by the signed sum of branches.
    lf = l @ f
    m = lf @ r.T
    lu, piv = jl.lu_factor(m)
    det = jnp.prod(jnp.diag(lu)) * jnp.where((piv != jnp.arange(28)).sum() % 2, -1., 1.)
    inv = jl.lu_solve((lu, piv), jnp.eye(28, dtype=m.dtype))
    for k, (p, q, bf, fbt, bfb) in enumerate(tables):
        a, b = bf @ r.T, lf if k == 0 else l @ fbt
        u, v = a @ inv, inv @ b
        w = (inv @ p).T @ q
        if k == 0:
            c = c + (u.T*dl).sum() + (v*dr).sum() + (w*df).sum()
        # Rank-one mixed derivative, including the same-site crossing.
        A, C = u @ p, v.T @ q
        left, right = jnp.diag(A), jnp.diag(C)
        z = bfb - u @ b
        pair = left[:, None]*right + w*z
        exch = A.T*C + w*z.T
        same = left[:,None]*left + right[:,None]*right - A*A.T - C*C.T
        h = weights[k]
        direct = (h[0] + h[5]*(doub[:,None]+doub) + h[6]*(hol[:,None]+hol)
                  + h[7]*(mag[:,None]-mag) + h[8]*(doub[:,None]*hol+hol[:,None]*doub)
                  + h[9]*mag[:,None]*mag)
        c = c + (direct*pair + h[1]*exch + h[2]*same
                 + h[3]*(left+right)[:,None]*density
                 + h[4]*(left-right)[:,None]*mag).sum()
    return det*c


class Linear(nn.Module):
    spec: dict
    u: int
    count: int = 2

    @nn.compact
    def __call__(self, x, swap=-1):
        anchor = self.get_variable('anchor', 'stack')
        mean = self.get_variable('anchor', 'mean')
        _, unpack = ravel_pytree(anchor)
        d = self.param('orbital', nn.initializers.zeros, (345,), jnp.float64)
        alpha = self.param('response', nn.initializers.zeros, (self.count, 10, 15), jnp.float64)
        c = 1. - d @ mean[:345] - alpha.ravel() @ mean[345:]
        rel = jnp.asarray(self.spec['rel_idx'])
        shell = jnp.asarray(self.spec['shell_of'])[rel]
        weights = alpha[:, :, shell]  # -1 indexes the explicit onsite entry.
        model = onsite.Response(self.spec, self.u, parent=None)
        rows = x.astype(jnp.int32).reshape(-1, 128)
        primal, tangent = jax.jvp(lambda p: fields(model, p, rows, swap), (anchor,), (unpack(d),))
        left, right, f, lj = primal
        dl, dr, df, dj = tangent
        banks = [(None, f, f, f)]
        for g, b in onsite.filters()[1:self.count]:
            bf = b @ f
            banks.append((g, bf, f @ b.T, bf @ b.T))

        def signed(l, r, a, b, j, row):
            m, n = row.reshape(2,64)
            density, mag, doub, hol = m+n-.875, m-n, m*n, (1-m)*(1-n)
            ls, rs = [], []
            for g, bf, fbt, bfb in banks:
                p, q = (l, r) if g is None else (l @ g, r @ g)
                ls.append((p, q, bf, fbt, bfb))
                rs.append((q, p, bf, fbt, bfb))
            return (branch(l, r, a, b, f, df, ls, weights, c+j, density, mag, doub, hol)
                    + branch(r, l, b, a, f, df, rs, weights, c+j, density, -mag, doub, hol))

        amp = jax.vmap(signed)(left, right, dl, dr, dj, rows)
        z = lj + jnp.log(jnp.maximum(abs(amp), 1e-90)) + 1j*jnp.where(amp < 0, jnp.pi, 0.)
        return z.reshape(x.shape[:-1])


def build(instance):
    model = onsite.build(instance)
    return Linear(model.spec, model.u)


