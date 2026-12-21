"""Periodic 12 by 12, 58+58 at U/t=4. Projected B1 pairing with nonlinear three-layer orbital transport and spin exchange.
Only the Python numerical stack (NumPy, JAX, Flax) and the frozen state are needed.
"""
import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
import numpy as np
from jax.flatten_util import ravel_pytree


def geometry():
    xy = np.indices((12, 12)).reshape(2, -1).T
    around = (xy[:, None] + np.array([[1,0],[-1,0],[0,1],[0,-1]])) % 12
    delta = np.abs(xy[:, None] - xy)
    a, b = np.minimum(delta, 12 - delta).transpose(2, 0, 1)
    keys = [(i, j) for i in range(7) for j in range(i, 7) if i+j]
    keys.sort(key=lambda pair: (sum(i*i for i in pair), pair))
    shells = np.full((7, 7), 27, np.int32)
    for k, (i,j) in enumerate(keys):
        shells[i,j] = shells[j,i] = k
    return around @ [12,1], shells[a,b], np.array([7*a+b, 7*b+a])


def filters():
    xy = np.indices((12, 12)).reshape(2, -1).T
    k = xy*(2*np.pi/12)
    e = -2*np.cos(k).sum(1) - (np.sqrt(3)-2)
    cos = np.cos((xy[:, None]-xy) @ k.T)/144
    return [np.eye(144), np.eye(144)], [cos @ np.exp(-.3*np.maximum(0,v)) for v in (e,-e)]


def _dh(x, neighbors, g):
    # Cost change on a bond i -> j. On the square lattice (L >= 4)
    # the two sets of three other neighbors are disjoint.
    d, h = x[0] * x[1], (1 - x[0]) * (1 - x[1])
    nd = d[neighbors].sum(-1, dtype=jnp.int32)
    nh = h[neighbors].sum(-1, dtype=jnp.int32)
    gd, gh = jnp.pad(g, ((0, 0), (0, 2)))
    old = d * gd[nh] + h * gh[nd]
    # Change in cost at a neighboring site when a D or H is added/removed.
    add_d = h * (gh[nd + 1] - gh[nd])
    del_d = h * (gh[nd - 1] - gh[nd])
    add_h = d * (gd[nh + 1] - gd[nh])
    del_h = d * (gd[nh - 1] - gd[nh])

    def total(a):
        return a[neighbors].sum(-1)

    remove = jnp.where(d, total(del_d), total(add_h)) - old
    insert = jnp.where(h, total(del_h), total(add_d)) - old

    def change(i, j):
        # Exclude the other endpoint and evaluate both new center costs.
        left = remove[i] - jnp.where(d[i], del_d[j], add_h[j])
        right = insert[j] - jnp.where(h[j], del_h[i], add_d[i])
        return (
            left
            + right
            + (1 - d[i]) * gh[nd[i] + 1 - h[j]]
            + (1 - h[j]) * gd[nh[j] + 1 - d[i]]
        )

    return old.sum(), change



def fields(p, x, swap):
    neighbors, shells, axes = geometry()
    nn1 = jnp.asarray(neighbors, jnp.int32)
    vn = jnp.pad(p['v_nn_shell'], (0,1))[shells]
    vs = jnp.pad(p['v_ss_shell'], (0,1))[shells]
    g, dh = p['g_gutzwiller'][0], p['g_dh']
    gate, layers = p['gate'], (p['second'],p['third'])
    ids = jnp.arange(144)
    spin = jnp.arange(2)[:, None, None]

    def single(row):
        y = row.reshape(2,144)
        pos = jax.vmap(lambda a: jnp.nonzero(a, size=58)[0])(y)
        if swap >= 0:
            pos = pos.at[swap,:2].set(pos[swap,1::-1])
        q, m = y.sum(0) - 116/144, y[0]-y[1]
        density, mag = vn @ q, vs @ m
        cost, change = _dh(y, nn1, dh)
        logj = .5*(q @ density + m @ mag) - g*(y[0] @ y[1]) - cost
        i = pos[:, :, None]
        j = nn1[pos]
        a, b = y[1 - spin, i], y[1 - spin, j]
        sign = 1 - 2 * spin
        delta = (density[j] - density[i] + sign * (mag[j] - mag[i])
                 - vn[i, j] - vs[i, j] - g * (b-a) - change(i, j))
        # Environment excludes the two endpoints on this bond.
        charge, moment = q[nn1].sum(-1), m[nn1].sum(-1)
        c = gate[a, b]
        tau = (c[..., 0] + c[..., 1]*(charge[i]-q[j]) + c[..., 2]*(charge[j]-q[i])
               + sign*(c[..., 3]*(moment[i]-m[j]) + c[..., 4]*(moment[j]-m[i])))
        w = (1-y[spin, j]) * tau * jnp.exp(delta)
        orbitals = jax.nn.one_hot(pos, 144, dtype=jnp.float64)
        first = orbitals.at[spin, jnp.arange(58)[None, :, None], j].add(w)
        # Residual propagation on all sites, including vacant intermediates.
        # The field transports the quadratic + Gutzwiller part only.
        # Blocks that do not describe physical hops are learned messages.
        r, t = ids[:, None], nn1
        site = 2*y + y[::-1]
        potential = density + sign[:, 0]*mag - g*y[::-1]
        transport = jnp.exp(potential[:, t] - potential[:, :, None])
        bank = first
        for second in layers:
            h = second[site[:, :, None], site[:, t]]
            weight = (h[..., 0] + h[..., 1]*(charge[r]-q[t])
                      + h[..., 2]*(charge[t]-q[r])
                      + sign*(h[..., 3]*(moment[r]-m[t])
                              + h[..., 4]*(moment[t]-m[r])))
            weight *= transport
            transfer = jnp.zeros((2, 144, 144), dtype=weight.dtype)
            transfer = transfer.at[spin, r, t].set(weight)
            bank = bank + bank @ transfer
        return bank, logj
    banks, logs = jax.vmap(single)(x)
    return banks, p['f_r'][axes], logs


def anchor_log(p,x):
    banks, f, logs = fields(p,x,-1)
    def diff(pair):
        l,r=pair
        return jnp.linalg.det(l@f[0]@r.T) - jnp.linalg.det(l@f[1]@r.T)
    return logs + jnp.log(jnp.abs(jax.vmap(diff)(banks)))


def make_variables(base, w, mean):
    """Store the anchor as immutable state, with only linear weights in params."""
    n = len(w)
    return {'anchor': {'stack': base, 'mean': np.asarray(mean[:n])},
            'params': {'orbital': np.asarray(w[:292]), 'response': np.asarray(w[292:n]).reshape(2, 10, 28)}}


def branch(l, r, dl, dr, f, df, tables, weights, c, density, mag, doub, hol):
    # M=LFR^T. Reuse the unfiltered contractions for all three determinant
    # derivatives. This also avoids dividing by the signed sum of branches.
    lf = l @ f
    m = lf @ r.T
    lu, piv = jl.lu_factor(m)
    det = jnp.prod(jnp.diag(lu)) * jnp.where((piv != jnp.arange(58)).sum() % 2, -1., 1.)
    inv = jl.lu_solve((lu, piv), jnp.eye(58, dtype=m.dtype))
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


class Projected(nn.Module):
    @nn.compact
    def __call__(self, x, swap=-1):
        anchor = self.get_variable('anchor', 'stack')
        mean = self.get_variable('anchor', 'mean')
        _, unpack = ravel_pytree(anchor)
        d = self.param('orbital', nn.initializers.zeros, (292,), jnp.float64)
        alpha = self.param('response', nn.initializers.zeros, (2,10,28), jnp.float64)
        c = 1. - d @ mean[:292] - alpha.ravel() @ mean[292:]
        weights = alpha[:, :, geometry()[1]]
        rows = x.astype(jnp.int32).reshape(-1,288)
        primal, tangent = jax.jvp(lambda p: fields(p,rows,swap), (anchor,), (unpack(d),))
        banks, f, lj = primal
        db, df, dj = tangent
        g, b = map(jnp.asarray, filters()[1])
        bf = b @ f
        fbt, bfb = f @ b.T, bf @ b.T

        def signed(bank, vel, j, row):
            m, n = row.reshape(2,144)
            density, mag, doub, hol = m+n-116/144, m-n, m*n, (1-m)*(1-n)
            l, r = bank
            p, q = bank @ g
            def contribution(i):
                tables = [(l,r,f[i],f[i],f[i]), (p,q,bf[i],fbt[i],bfb[i])]
                return branch(l,r,vel[0],vel[1],f[i],df[i],tables,weights,c+j,density,mag,doub,hol)
            return contribution(0) - contribution(1)

        amp = jax.vmap(signed)(banks,db,dj,rows)
        z = lj + jnp.log(jnp.maximum(abs(amp),1e-90)) + 1j*jnp.where(amp<0,jnp.pi,0.)
        return z.reshape(x.shape[:-1])


def build(instance):
    if (instance['instance_id'] != 'Hubbard/square_144_P_58_4'
            or instance['params'] != {'Nf': 58, 'U': 4}
            or instance['model'] != 'Hubbard' or instance['lattice'] != 'square'
            or instance['n_sites'] != 144 or instance['boundary'] != 'P'):
        raise ValueError('Expected the periodic 12x12 Hubbard 58+58 instance at U/t=4')
    return Projected()
