"""Audit the five published results against the local verifier archive. No JAX needed."""

import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TRAINERS = [
    "run_dmrg_hchain.py", "train_spin.py", "train_dsl_lanczos_v2.py",
    "train_tj_lanczos_v2.py", "train_hubbard_lanczos_v4.py",
]
CHECKS = ["logpsi_check.json"] * 3 + ["check2.json", "ls3_v4_check.json"]


def require(condition, context):
    if not condition:
        raise ValueError(context)


def read(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def collect(number):
    folder, = (ROOT / "pilot_receipts").glob(f"target{number}_*")
    paths = {p.name: p.relative_to(ROOT).as_posix() for p in sorted(folder.iterdir())
             if p.is_file() and not p.name.startswith(".")}
    prefix = "ls3_v4_" if number == 5 else ""
    combined = paths[prefix + "combined.json"]
    card = read(combined)
    instance = "code/instances/" + card["instance_id"] + ".json"
    require(read(instance)["instance_id"] == card["instance_id"], instance)
    require(card["verified"] and card["claim_ready"] and not card["problems"], combined)
    require(card["second_sampler"] and card["variants"] == ["first", "second"], combined)
    check = read(paths[CHECKS[number - 1]])
    require(check["pass"] and check["n"] == 64 and check["max_abs_dphase"] == 0
            and check["max_abs_dlog_abs"] == (1.0857093002414331e-11 if number == 5 else 0), folder)

    a, b = card["measurements"]
    scores = []
    for seed, m in enumerate((a, b), 1):
        path = paths[prefix + f"score_{seed}.json"]
        s = read(path)
        require(all(s[k] == v for k, v in m.items()), path)
        require(s["instance_id"] == card["instance_id"] and s["state_hash"] == a["state_hash"]
                and s["seed"] == seed and s["variant"] == card["variants"][seed - 1]
                and s["qualified"] and s["status"] == "warn", path)
        require("QMBL_CHILD_SANDBOX=0" in s["isolation"]["isolation"], path)
        scores.append(s)
    first, second = scores
    require(first["state_spec"] == second["state_spec"] and first["state"] == second["state"], combined)
    _, model, builder = first["state_spec"].split(":")
    trainer = Path(model).with_name(TRAINERS[number - 1]).as_posix()
    for file, function in ((model, builder), (trainer, "main")):
        require(f"def {function}(" in (ROOT / file).read_text(), file)

    ea, eb = a["energy_per_site"], b["energy_per_site"]
    sa, sb = a["sigma_per_site"], b["sigma_per_site"]
    wa, wb = 1 / sa**2, 1 / sb**2
    energy = (wa * ea + wb * eb) / (wa + wb)
    sigma = 1 / math.sqrt(wa + wb)
    agreement = abs(ea - eb) / math.hypot(sa, sb)
    for key, value in (("energy_per_site", energy), ("sigma_per_site", sigma),
                       ("agreement_sigmas", agreement)):
        require(math.isclose(card[key], value, rel_tol=1e-14), (combined, key))
    require(agreement <= 2.5, combined)
    record = card["target"]
    margin = None
    if number == 1:
        require(record is None and card["first_state_candidate"] and card["new_record"] is None, combined)
    else:
        margin = record["energy_per_site"] - card["energy_per_site"]
        require(card["new_record"] and margin > 2 * math.hypot(sigma, record["sigma_per_site"]), combined)
    checkpoint = Path(first["state"]).name
    digest = None
    if "sha256.txt" in paths:
        sha, name = (folder / "sha256.txt").read_text().split()
        if name == checkpoint:
            digest = sha
    return {
        "pilot_target": number, **card,
        "first_state_candidate": card.get("first_state_candidate", False),
        "prior_record": record, "margin_per_site": margin,
        "state_hash": a["state_hash"], "checkpoint": checkpoint,
        "checkpoint_sha256": digest, "state_spec": first["state_spec"],
        "instance_file": instance, "winning_code": {"model": model, "trainer": trainer},
        "receipt_paths": paths,
    }


def table_rows(r):
    n = r["pilot_target"]
    link, = [p for p in r["receipt_paths"].values() if p.endswith("combined.json")]
    m = r["measurements"]
    target = r["target"]
    label = ["First candidate", "Fu 2024", "Iqbal 2016", "Sorella 2002", "mVMC"][n - 1]
    ref = f'{label} {target["energy_per_site"]}' if target else label
    yield (f'| [T{n}]({link}) | `{r["instance_id"]}` | {r["energy_per_site"]} | '
           f'{r["sigma_per_site"]} | {ref} | {r["margin_per_site"] or "—"} |')
    yield (f'| T{n} | {m[0]["energy_per_site"]} | {m[0]["wall_s"]} | '
           f'{m[1]["energy_per_site"]} | {m[1]["wall_s"]} | {r["agreement_sigmas"]} |')

    state, count = [
        ("MPS", 327680), ("LatticeViT", 60792), ("Signed DSL 2-LS", 2),
        ("t–J 2-LS", 96), ("Hubbard v4 3-LS", 132),
    ][n - 1]
    warm = "Unreported"
    if n == 4:
        warm = read(r["receipt_paths"]["benchmark.json"])[2]["ms_per_eval_64_128_256"][2]
    if n == 5:
        stage = read(r["receipt_paths"]["summary.json"])["stages"]["3"]
        warm = stage["benchmark"]["batches"]["256"]["ms_per_eval"]
    gain = r["margin_per_site"]
    if n == 1:
        gain = r["below_estimates"][0]["energy_per_site"] - r["energy_per_site"]
    units = ["µHa", "milli-J₁", "milli-J₁", "milli-t", "milli-t"][n - 1]
    scale = 1e6 if n == 1 else 1e3
    minutes = sum(seed["wall_s"] for seed in m) / 60
    yield (f'| T{n} {state} | {r["energy_per_site"]} | {r["sigma_per_site"]} | '
           f'{gain * scale:.6f} {units} | {count:,} | {warm} | {minutes:.2f} |')


def check_diagnostics(rows):
    book = (ROOT / "QMBL_WORKBOOK.md").read_text(encoding="utf-8")
    front = (ROOT / "README.md").read_text(encoding="utf-8")
    for r in rows:
        n = r["pilot_target"]
        for ref in r["below_estimates"]:
            require(str(ref["energy_per_site"]) in front, ref)
        a, b = r["measurements"]
        require(f'| {a["n_samples"]} / {b["n_samples"]} |' in book, n)
        if n in (3, 5):
            combined = math.hypot(r["sigma_per_site"], r["target"]["sigma_per_site"])
            require(f'{r["margin_per_site"] / combined:.2f}σ' in book, n)

    h4 = read(rows[0]["receipt_paths"]["ed_gate_h4.json"])
    require(h4["pass"] and all(str(h4[k]) in book for k in ("delta_total", "rel")), "H4")
    tj = rows[3]["receipt_paths"]
    timings = read(tj["benchmark.json"])
    for i, dev in enumerate(read(tj["energy.json"])):
        warm = timings[i]["ms_per_eval_64_128_256"][2] if i < 3 else "Unreported"
        require(f'| {dev["energy"]} | {warm} |' in book, dev)
    hub = rows[4]["receipt_paths"]
    check = read(hub["ls2_v4_check.json"])
    require(check["pass"] and check["max_abs_dphase"] == check["max_abs_dlog_abs"] == 0, hub)
    summary = read(hub["summary.json"])
    require(len(summary["joint"]) == 40 and not any(j["accepted"] for j in summary["joint"]),
            "joint SR history")
    cubic = summary["stages"]["3"]
    holdout = cubic["holdout"]
    for key in ("energy", "chain_jackknife", "weight_ess", "samples"):
        require(str(holdout[key]) in book, key)
    require(str(summary["elapsed_seconds"]) in book, "training seconds")
    warm_rows = [timings[2]["ms_per_eval_64_128_256"]]
    for order in ("2", "3"):
        batches = summary["stages"][order]["benchmark"]["batches"]
        warm_rows.append([batches[b]["ms_per_eval"] for b in ("64", "128", "256")])
    for values in warm_rows:
        require(" | ".join(map(str, values)) in book, values)


def main():
    rows = [collect(n) for n in range(1, 6)]
    require(sum(len(r["receipt_paths"]) for r in rows) == 28, "receipt inventory")
    require(read("results.json")["results"] == rows, "results.json differs from the receipts")
    for name, index in (("README.md", 0), ("QMBL_WORKBOOK.md", 1), ("QMBL_WORKBOOK.md", 2)):
        lines = (ROOT / name).read_text().splitlines()
        for row in rows:
            expected = list(table_rows(row))[index]
            require(lines.count(expected) == 1, (name, expected))
    check_diagnostics(rows)
    print("Verified 5 combined results, 10 seed scores, all result tables and archived diagnostics.")


if __name__ == "__main__":
    main()
