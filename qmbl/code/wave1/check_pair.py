"""Check PH conjugation independently of the fitted Lanczos coefficients."""
import json
from pathlib import Path
import sys

import jax
import jax.numpy as jnp
import numpy as np
from qrec_verify import hamiltonians, score

from hubbard import parity, build_partner, build_two_ls
from models_v2 import build_stage_a


def sign(row):
    # Explicit operator application, highest occupied mode first.
    n = len(row) // 2
    full = np.ones_like(row)
    result = 1
    for i in np.flatnonzero(row)[::-1]:
        a, b = divmod(i % n, int(n**0.5))
        if (a + b + int(full[:i].sum())) % 2:
            result *= -1
        full[i] = 0
    return result


def connections(system, x):
    y, h = system.hamiltonian.get_conn_padded(jnp.asarray(x))
    return np.asarray(y, dtype=np.int8), np.asarray(h).real


def check_rows(lo, hi, x):
    low, high = connections(lo, x), connections(hi, 1 - x)
    n = lo.n_sites
    shift = 4 * (n - int(x[0].sum()))
    signs = np.asarray([sign(row) for row in x])
    np.testing.assert_array_equal(1 - 2 * np.asarray(parity(x)), signs)
    count = 0
    for i, row in enumerate(x):
        # Compare by configuration, independent of connection ordering.
        delta = {row.tobytes(): shift}
        for y, t in zip(low[0][i], low[1][i]):
            if t:
                key = y.tobytes()
                delta[key] = delta.get(key, 0) + t * signs[i] * sign(y)
                count += 1
        for z, t in zip(high[0][i], high[1][i]):
            if t:
                key = (1 - z).tobytes()
                delta[key] = delta.get(key, 0) - t
        assert not any(delta.values()), delta
    print("exact signed rows", len(x), "nonzero terms", count, "shift", shift)
    return low, high


def check_actions(inst, system, v, x):
    """At U=4 sum every signed path of length <=2 for actual 6x6 weights."""
    base = jax.jit(build_stage_a(inst).apply)
    shift = float(v["params"]["shift"][0])
    params = {"params": {k: t for k, t in v["params"].items() if k not in ("alpha", "shift")}}

    def psi(rows):
        flat = rows.reshape(-1, 72)
        return np.exp(np.asarray(base(params, flat))).real.reshape(rows.shape[:-1])

    y, h = connections(system, x)
    z, g = connections(system, y.reshape(-1, 72))
    p, q = psi(x), psi(y)
    first = (h * q).sum(1) - shift * p
    neighbor = (g * psi(z)).sum(1).reshape(q.shape) - shift * q
    reference = np.stack([first, (h * neighbor).sum(1) - shift * first], axis=1)
    values, logj = jax.jit(build_two_ls(inst).apply, static_argnames=("basis",))(v, x, basis=True)
    actual = np.asarray(values[:, 1:] * jnp.exp(logj[:, None]))
    errors = np.linalg.norm(actual - reference, axis=0) / np.linalg.norm(reference, axis=0)
    print("36-site relative K and K^2 errors", errors)
    assert np.all(errors < 1e-10)


def main():
    a, b = [json.loads(Path(p).read_text()) for p in sys.argv[1:3]]
    # Entire 4x4 one-pair sector and its 15-pair partner.
    small = [hamiltonians.build(dict(a, n_sites=16, params=dict(Nf=k, U=4),
                                    instance_id=f"Hubbard/square_16_P_{k}_4"))
             for k in (1, 15)]
    eye = np.eye(16, dtype=np.int8)
    check_rows(*small, np.column_stack([eye.repeat(16, axis=0), np.tile(eye, (16, 1))]))

    lo, hi = map(hamiltonians.build, (a, b))
    x = np.asarray(lo.hilbert.random_state(jax.random.key(21), size=16, dtype=jnp.int8))
    low, high = check_rows(lo, hi, x)
    v = jax.device_put(score.load_variables(sys.argv[3]))
    check_actions(a, lo, v, x[:4])
    base, partner = jax.jit(build_two_ls(a).apply), jax.jit(build_partner(b).apply)
    np.testing.assert_allclose(np.exp(partner(v, 1-x) - base(v, x)),
                               [sign(row) for row in x], rtol=0, atol=1e-12)

    def local(fn, rows, connections):
        y, h = connections
        # Avoid invalid padding and keep memory bounded on the GPU.
        y = np.where(h[..., None] != 0, y, rows[:, None, :])
        log = np.asarray(fn(v, rows))
        neighbor = np.stack([np.asarray(fn(v, part)) for part in y])
        # Both states are real. Reconstruct their signs exactly.
        sign_ratio = np.where(neighbor.imag == log.imag[:, None], 1., -1.)
        return (h * sign_ratio * np.exp(neighbor.real - log.real[:, None])).sum(1) / 36

    error = np.max(np.abs(local(partner, 1-x, high) - local(base, x, low) - 4/3))
    print("36-site max local energy shift error", float(error))
    assert error < 1e-12


if __name__ == "__main__":
    main()
