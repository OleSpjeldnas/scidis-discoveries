"""Theorem 0.2 checked directly for small N: expand the immanants of U T L over strand tuples (stdlib only)."""
from collections import Counter, defaultdict

from verify_embedding import Phi, require


def step(states, src, dst):
    new = Counter()
    for (s, mono), c in states.items():
        at = [j for j, level in enumerate(s) if level == src]
        for mask in range(1 << len(at)):
            t = list(s)
            for b, j in enumerate(at):
                if mask >> b & 1:
                    t[j] = dst
            new[(tuple(t), mono + (mask.bit_count(),))] += c
    return new


def check(N, corrupt=False):
    """Monomials (exponents of all u, t, l) -> group algebra element -> coefficients of all phi_lambda at once."""
    r = N - 1
    states = {(tuple(range(1, N + 1)), ()): 1}
    for b in range(1, r + 1):
        for i in range(1, N - b + 1):
            states = step(states, i, i + 1)
    mid = Counter()
    for (s, mono), c in states.items():
        mid[(s, mono + tuple(s.count(j) for j in range(1, N + 1)))] += c
    states = mid
    for b in range(1, r + 1):
        for i in range(r, b - 1, -1):
            states = step(states, i + 1, i)
    by_mono = defaultdict(Counter)
    for (s, mono), c in states.items():
        if len(set(s)) == N:
            by_mono[mono][s] += c
    for z in by_mono.values():
        if corrupt:
            z = {w: c for w, c in z.items() if w != tuple(range(1, N + 1))}
        require(min(Phi(z).values(), default=0) >= 0)
    return len(by_mono)


def run(corrupt=False):
    return [f"direct expansion N={N}: {check(N, corrupt)} monomials, all coefficients nonnegative" for N in (2, 3, 4)]


if __name__ == "__main__":
    print("\n".join(run()))
