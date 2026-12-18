"""Train the two spin states. The last update at each coupling starts the next."""
import argparse
import json
import sys
from pathlib import Path

import flax.serialization as fs
import jax
import jax.numpy as jnp
import netket as nk
import numpy as np
import optax

from spin import honeycomb, square


def restore(model, variables, previous, x):
    """Embed T2 exactly at the first frustrated stage, including its Marshall sign."""
    if "head_real" in previous["params"]:
        params = dict(previous["params"])
        params["head_amp"] = params.pop("head_real")
        params["head_phase_1"] = variables["params"]["head_phase_1"]
        params["head_phase_2"] = jax.tree.map(jnp.zeros_like, variables["params"]["head_phase_2"])
        restored = {"params": params}
        np.testing.assert_allclose(model.apply(restored, x),
                                   model.clone(complex_readout=False).apply(previous, x),
                                   rtol=0, atol=1e-10)
        # With a real Hamiltonian, zero phase is stationary. After checking
        # the transfer, seed the residual with a small, nonzero output.
        params["head_phase_2"] = jax.tree.map(lambda t: 0.1 * t, variables["params"]["head_phase_2"])
        return restored
    return previous


def train(args):
    sys.path.insert(0, args.verifier_dir)
    from qrec_verify import hamiltonians

    inst = json.loads(args.instance_file.read_text())
    is_honey = inst["lattice"].startswith("honeycomb")
    stages = [0.0, 0.1, inst["params"]["J2"]] if is_honey else [inst["params"]["J2"]]
    if len(stages) != len(args.steps) or min(args.steps) < 1:
        raise ValueError("Supply one positive step count per coupling")
    args.out.mkdir(parents=True, exist_ok=True)
    previous = None
    for index, (j2, steps) in enumerate(zip(stages, args.steps)):
        system = hamiltonians.build(inst, J2=j2)
        assert system.meta["J2"] == j2
        phase = is_honey and index > 0
        model = honeycomb(inst).clone(complex_readout=phase) if is_honey else square(inst)
        sampler = nk.sampler.MetropolisExchange(
            system.hilbert, graph=system.graph, d_max=2,
            n_chains=args.chains, sweep_size=system.n_sites)
        vs = nk.vqs.MCState(sampler, model, n_samples=args.samples, seed=42 + index,
                            n_discard_per_chain=args.discard, chunk_size=args.chunk)
        if previous is not None:
            x = system.hilbert.random_state(jax.random.key(0), size=4)
            vs.variables = restore(model, vs.variables, previous, x)
        print(f"J2={j2} parameters={vs.n_parameters} phase={phase} steps={steps}")
        rate = 0.03 if is_honey and not index else 0.01
        driver = nk.driver.VMC_SR(
            system.hamiltonian, optax.sgd(optax.cosine_decay_schedule(rate, steps, alpha=0.1)),
            variational_state=vs, momentum=0.8, use_ntk=True,
            mode="complex" if phase else "real", chunk_size_bwd=args.chunk,
            diag_shift=optax.cosine_decay_schedule(0.01, steps, alpha=0.02))

        def monitor(i, log, driver):
            energy = log["Energy"]
            if not np.isfinite([energy.mean, energy.variance]).all():
                raise FloatingPointError(energy)
            if i % 25 == 0 or i == steps - 1:
                print(i, float(energy.mean.real) / (4 * system.n_sites), float(energy.variance))
                (args.out / f"j2_{j2}.msgpack").write_bytes(fs.to_bytes(vs.variables))
            return True

        if phase:
            initial_phase = vs.variables["params"]["head_phase_2"]["kernel"]
        driver.run(n_iter=steps, callback=monitor, show_progress=False)
        if phase:
            delta = vs.variables["params"]["head_phase_2"]["kernel"] - initial_phase
            print("phase kernel update", float(jnp.linalg.norm(delta)))
        previous = vs.variables
        (args.out / f"j2_{j2}.msgpack").write_bytes(fs.to_bytes(previous))
        if not all(np.isfinite(t).all() for t in jax.tree.leaves(previous)):
            raise FloatingPointError("nonfinite SR update")
    (args.out / "state_last.msgpack").write_bytes(fs.to_bytes(previous))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance-file", type=Path, required=True)
    parser.add_argument("--verifier-dir", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--steps", nargs="+", type=int, required=True)
    parser.add_argument("--chains", type=int, default=64)
    parser.add_argument("--samples", type=int, default=2048)
    parser.add_argument("--chunk", type=int, default=256)
    parser.add_argument("--discard", type=int, default=2)
    train(parser.parse_args())
