"""Re-export the exact scored tree, compare batches, and test spin symmetries."""
import argparse
import hashlib
import json
import time
from pathlib import Path

import jax
from jax import export
import jax.numpy as jnp
import numpy as np
from qrec_verify import hamiltonians, score


def spin_checks(fn, x):
    honey = x.shape[1] == 98
    grid = x.reshape((-1, 7, 7, 2) if honey else (-1, 16, 16, 1))
    tests = {"flip": (-grid, -1 if honey else 1),
             "tx": (jnp.roll(grid, 1, 1), 1), "ty": (jnp.roll(grid, 1, 2), 1)}
    if not honey:
        tests.update(rotation=(jnp.rot90(grid, axes=(1, 2)), 1),
                     reflection=(jnp.flip(grid, axis=1), 1))
    reference = fn(x)
    for name, (transformed, sign) in tests.items():
        ratio = np.exp(np.asarray(fn(transformed.reshape(x.shape)) - reference))
        np.testing.assert_allclose(ratio, sign, rtol=0, atol=1e-9)
        print(name, float(np.max(np.abs(ratio - sign))))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance-file", type=Path, required=True)
    parser.add_argument("--params", type=Path, required=True)
    parser.add_argument("--state", required=True)
    parser.add_argument("--configs", type=Path, required=True)
    args = parser.parse_args()
    inst = json.loads(args.instance_file.read_text())
    system = hamiltonians.build(inst)
    samplers = [f(system, inst) for f in (score.default_sampler, score.second_sampler)]
    print(inst["instance_id"], "chains", [s.n_chains for s in samplers],
          "sha256", hashlib.sha256(args.params.read_bytes()).hexdigest())
    model = score.build_model(args.state.removeprefix("flax:"), inst)
    v = jax.device_put(score.load_variables(args.params))
    if not all(np.isfinite(a).all() for a in jax.tree.leaves(v)):
        raise FloatingPointError("nonfinite variables")
    data = np.load(args.configs)
    x = jnp.asarray(data["x"], dtype=jnp.float64)
    assert x.shape[0] == 64 and np.isfinite(data["logpsi"]).all()
    model.init(jax.random.key(0), jnp.ones_like(x[:1]))
    fn = jax.jit(model.apply)
    b, = export.symbolic_shape("b")
    spec = jax.ShapeDtypeStruct((b, x.shape[1]), x.dtype)
    program = export.deserialize(export.export(fn)(v, spec).serialize())
    for size in (7, 64):
        direct = np.asarray(fn(v, x[:size]))
        actual = np.asarray(program.call(v, x[:size]))
        assert actual.shape == (size,) and np.isfinite(actual).all()
        np.testing.assert_allclose(actual, direct, rtol=0, atol=1e-9)
        np.testing.assert_allclose(actual, data["logpsi"][:size], rtol=0, atol=1e-9)
        print("export", size, float(np.max(np.abs(actual - direct))))
    spin = inst["model"] == "J1J2"
    if spin:
        spin_checks(lambda y: fn(v, y), x)
    if jax.default_backend() == "gpu":
        sizes = (1024, 4096, 8192) if spin else (64, 128, 256)
        for size in sizes:
            batch = jnp.tile(x, (size // len(x), 1))
            program.call(v, batch).block_until_ready()
            times = []
            for _ in range(5):
                start = time.perf_counter()
                program.call(v, batch).block_until_ready()
                times.append((time.perf_counter() - start) * 1e6 / size)
            print("warm us/config", size, np.median(times))


if __name__ == "__main__":
    main()
