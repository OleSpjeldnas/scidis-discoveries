#!/usr/bin/env python3
"""Exact finite verification for the 5/3 deterministic FIFO buffer algorithm.

Checks:
1. Exact rational identities of Section 2.3 (constants at b = 2/3), the
   inequality 25 < 27, the lower-bound corner (3 - 2x)/(2 - 2x + y) = 5/3 at
   (1/3, 1/15), and the potential-barrier witness's parameter inequalities,
   t = 1 cut values G_i(1) (0 <= i <= 11), and two action deltas at five
   sampled values of b in [3/5, 2/3) (plus the b = 2/3 endpoint for z).
2. Exact rational replays of the three lower-bound witness families
   (preemption tree, waiting phase, rising phase with fillers) for three
   threshold lists across B in {2, 6, 20}, plus the explicit depth-2 batch
   at B = 7 (22 replays total).
3. Exact Q(sqrt(2)) algebraic checks for Claim C4 (single-threshold
   PG(2 + sqrt(2)) constants, gap inequalities, and lower-bound equalities)
   and 7 exact Q(sqrt(2)) witness replays for PG(2 + sqrt(2)).
4. Exhaustive exact integer check of the scaled potential 9*V(Q, S) across
   all ordered queue words Q and shadow multisets S of size <= B over the
   alphabet {1, 3, 5, 15, 16} for B = 1, 2, 3, 4.

Run:
  python3 verification/check.py
  python3 verification/check.py --json
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product


def require(cond: bool, detail: object = 'verification check failed') -> None:
    if not cond:
        raise AssertionError(detail)


def check_identities() -> dict[str, bool]:
    b = F(2, 3)
    r = 1 + b
    c = b * b
    theta = (1 - c) / r
    eta = (1 - 2 * c) / r
    require(r == F(5, 3))
    require(c == F(4, 9))
    require(theta == F(1, 3))
    require(eta == F(1, 15))
    require(r * (theta + eta) == b)
    require(b - c == b * theta)
    require(theta <= c)
    require(1 - c <= 2 * c)
    require(c + r * theta == 1)
    require(r * eta == 1 - 2 * c)
    require(b >= c)
    require(eta <= theta <= 1)
    require(25 < 27)  # (5/3)^2 < 3

    # Lower-bound corner check: (3 - 2x) / (2 - 2x + y) at (1/3, 1/15)
    x, y = F(1, 3), F(1, 15)
    require(x + y == F(2, 5) == 1 - 1 / r)
    require((3 - 2 * x) / (2 - 2 * x + y) == F(5, 3))

    # Barrier identities across sample b in [3/5, 2/3)
    for b_val in (F(3, 5), F(5, 8), F(63, 100), F(65, 100), F(666, 1000)):
        rv = 1 + b_val
        cv = b_val * b_val
        tv = 1 - b_val
        dv = (2 - 3 * b_val) / 4
        yv = tv - dv
        zv = (1 - 2 * cv) / rv - dv
        uv = (1 + cv) / rv
        sv = (11 - 12 * b_val - cv - 2 * rv * dv) / 19

        require(0 < dv <= F(1, 20))
        require(0 < zv < yv < tv < uv < 1)
        require(0 < sv < cv)
        require(11 * rv - 20 * b_val == 11 - 9 * b_val <= 19 * cv)
        require(8 * rv >= 20 * b_val)
        require(11 <= 20 * b_val)
        require(cv + rv * uv >= 1)  # a_1(u) = 1
        require(cv + rv * yv < 1)  # a_1(y) = c + r*y
        require(cv + rv * zv < 1)  # a_1(z) = c + r*z
        require(rv * (yv + zv) == b_val + 2 * rv * dv)

        q_list = [yv, uv, zv] + [F(1)] * 8
        a1 = lambda q: min(F(1), cv + rv * q)
        for i in range(4):
            g_i_1 = rv * sum(q_list[i:]) + sum(a1(q) for q in q_list[:i]) - 20 * b_val - 19 * sv
            expected = F(0) if i in (1, 3) else -cv
            require(g_i_1 == expected, (b_val, i, g_i_1, expected))
        for i in range(4, 12):
            g_i_1 = rv * sum(q_list[i:]) + sum(a1(q) for q in q_list[:i]) - 20 * b_val - 19 * sv
            require(g_i_1 == -(i - 3) * b_val < 0)

        require(a1(yv) - 1 == -rv * dv)
        require(-rv * yv + a1(yv) + 1 + a1(zv) - 2 == -rv * dv)
        require(uv > b_val / rv and F(1) > b_val / rv)

    # Symbolic endpoint check: for b = 2/3, d = 0, z = 1/15 > 0.
    require((1 - 2 * F(4, 9)) / F(5, 3) == F(1, 15) > 0)
    return {"identities_passed": True, "barrier_passed": True}


class Qsqrt2:
    """Exact element a + b*sqrt(2) over Q."""

    __slots__ = ("a", "b")

    def __init__(self, a: F | int, b: F | int = 0) -> None:
        self.a = F(a)
        self.b = F(b)

    def _coerce(self, other: object) -> Qsqrt2:
        if isinstance(other, Qsqrt2):
            return other
        if isinstance(other, (int, F)):
            return Qsqrt2(other, 0)
        return NotImplemented

    def __add__(self, other: object) -> Qsqrt2:
        o = self._coerce(other)
        return NotImplemented if o is NotImplemented else Qsqrt2(self.a + o.a, self.b + o.b)

    def __radd__(self, other: object) -> Qsqrt2:
        return self.__add__(other)

    def __sub__(self, other: object) -> Qsqrt2:
        o = self._coerce(other)
        return NotImplemented if o is NotImplemented else Qsqrt2(self.a - o.a, self.b - o.b)

    def __rsub__(self, other: object) -> Qsqrt2:
        o = self._coerce(other)
        return NotImplemented if o is NotImplemented else Qsqrt2(o.a - self.a, o.b - self.b)

    def __mul__(self, other: object) -> Qsqrt2:
        o = self._coerce(other)
        if o is NotImplemented:
            return NotImplemented
        return Qsqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, other: object) -> Qsqrt2:
        return self.__mul__(other)

    def __truediv__(self, other: object) -> Qsqrt2:
        o = self._coerce(other)
        if o is NotImplemented:
            return NotImplemented
        denom = o.a * o.a - 2 * o.b * o.b
        return self * Qsqrt2(o.a / denom, -o.b / denom)

    def __neg__(self) -> Qsqrt2:
        return Qsqrt2(-self.a, -self.b)

    def __pow__(self, n: int) -> Qsqrt2:
        if n < 0:
            return Qsqrt2(1) / (self ** (-n))
        res = Qsqrt2(1)
        for _ in range(n):
            res = res * self
        return res

    def _sign(self) -> int:
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        diff = self.a * self.a - 2 * self.b * self.b
        if self.a > 0:
            return 1 if diff > 0 else -1
        return -1 if diff > 0 else 1

    def __eq__(self, other: object) -> bool:
        o = self._coerce(other)
        return False if o is NotImplemented else (self.a == o.a and self.b == o.b)

    def __lt__(self, other: object) -> bool:
        o = self._coerce(other)
        return NotImplemented if o is NotImplemented else (self - o)._sign() < 0

    def __le__(self, other: object) -> bool:
        o = self._coerce(other)
        return NotImplemented if o is NotImplemented else (self - o)._sign() <= 0

    def __gt__(self, other: object) -> bool:
        o = self._coerce(other)
        return NotImplemented if o is NotImplemented else (self - o)._sign() > 0

    def __ge__(self, other: object) -> bool:
        o = self._coerce(other)
        return NotImplemented if o is NotImplemented else (self - o)._sign() >= 0


def replay_totals(cap: int, thresholds: tuple, batches: list[list], zero) -> tuple:
    q: list = []
    s: list = []
    a_total = zero
    o_total = zero
    for batch in batches:
        for v in batch:
            s.append(v)
            if len(s) > cap:
                s.remove(min(s))
            for ratio in thresholds:
                j = next((idx for idx, x in enumerate(q) if x <= ratio * v), None)
                if j is None:
                    break
                q.pop(j)
            if len(q) < cap:
                q.append(v)
            elif min(q) < v:
                q.remove(min(q))
                q.append(v)
        if q:
            a_total = a_total + q.pop(0)
        if s:
            val = max(s)
            s.remove(val)
            o_total = o_total + val
    return a_total + sum(q, zero), o_total + sum(s, zero)


def check_witnesses() -> dict[str, int | bool]:
    def totals(cap: int, thresholds: tuple[F, ...], batches: list[list[F]]) -> tuple[F, F]:
        return replay_totals(cap, thresholds, batches, F(0))

    threshold_lists = [
        (F(1, 3), F(1, 15)),
        (F(7, 20), F(1, 25), F(1, 100)),
        (F(1, 4),),
    ]
    replays = 0
    for ratios in threshold_lists:
        x, y = (ratios + (F(0),))[:2]

        def tree(v: F, depth: int) -> list[F]:
            if depth == 0:
                return [v]
            return tree(x * v, depth - 1) + (tree(y * v, depth - 1) if y else []) + [v]

        d = 6
        seq = tree(F(1), d)
        require(totals(len(seq), ratios, [seq]) == (1, sum((x + y) ** j for j in range(d + 1))))
        replays += 1

        for cap in (2, 6, 20):
            m = 10
            z = x + F(1, 100)
            w = [z ** (-j) for j in range(m + 1)]
            seq2 = [[v] for v in w[1:] for _ in range(cap - 1)]
            seq2[0] = [w[0]] * (cap - 1) + seq2[0]
            seq2.append([w[-1]] * cap)
            a, o = totals(cap, ratios, seq2)
            require(a == (cap - 1) * sum(w[:-1]) + cap * w[-1])
            require(o >= (cap - 1) * sum(w[1:]) + cap * w[-1])
            replays += 1

            f = y + F(1, 100)
            w = [x ** (-j) for j in range(m + 1)]
            half = cap // 2
            seq3: list[list[F]] = []
            for v in w[1:]:
                seq3.append([f * v] * half + [v] * half)
                seq3.extend([[]] * (half - 1))
            seq3[0] = [w[0]] * half + seq3[0]
            seq3.append([w[-1]] * cap)
            a, o = totals(cap, ratios, seq3)
            require(a == half * f * sum(w[1:]) + cap * w[-1])
            require(o >= half * sum(w[1:]) + cap * w[-1])
            replays += 1

    # Also verify explicit depth-2 batch [25, 5, 75, 5, 1, 15, 225] for B=7.
    depth2 = [F(25), F(5), F(75), F(5), F(1), F(15), F(225)]
    a2, o2 = totals(7, (F(1, 3), F(1, 15)), [depth2])
    require((a2, o2) == (F(225), F(351)))
    replays += 1

    return {"witness_replays": replays, "witnesses_passed": True}


def check_pg() -> dict[str, int | bool]:
    """Exact Q(sqrt(2)) checks for Claim C4: PG(2 + sqrt(2))."""
    one = Qsqrt2(1)
    sqrt2 = Qsqrt2(0, 1)
    b = Qsqrt2(0, F(1, 2))  # 1 / sqrt(2)
    r = one + b             # 1 + 1 / sqrt(2)
    c = b * b               # 1 / 2
    theta = (one - c) / r   # 1 - 1 / sqrt(2) = 1 / (2 + sqrt(2))

    require(b * b == Qsqrt2(F(1, 2)))
    require(c == Qsqrt2(F(1, 2)))
    require(theta == one - b)
    require(theta == one / (Qsqrt2(2) + sqrt2))
    require(r * theta == Qsqrt2(F(1, 2)))
    require(r * theta < b)
    require(b - c == b * theta)
    require(c + r * theta == one)
    require(one - c == c)
    require(r - b - one == Qsqrt2(0))
    require(Qsqrt2(0) < theta < c < b < one)

    # Gap inequalities: sqrt(3) - (1 + 1/sqrt(2)) > 0.02494 and (1 + 1/sqrt(2)) - 5/3 > 0.04044
    u = r + Qsqrt2(F(2494, 100000))
    require(u > 0 and u * u < Qsqrt2(3))
    require(r - Qsqrt2(F(5, 3)) > Qsqrt2(F(4044, 100000)))

    # Lower-bound equalities at x = theta, y = 0
    require(Qsqrt2(2) - theta == r)
    require((Qsqrt2(3) - 2 * theta) / (Qsqrt2(2) - 2 * theta) == r)
    require(one + one / (2 * (one - theta)) == r)

    # Exact Q(sqrt(2)) witness replays for PG(2 + sqrt(2))
    zero = Qsqrt2(0)
    ratios = (theta,)
    pg_replays = 0

    def tree(v: Qsqrt2, depth: int) -> list[Qsqrt2]:
        if depth == 0:
            return [v]
        return tree(theta * v, depth - 1) + [v]

    d = 6
    seq = tree(one, d)
    require(replay_totals(len(seq), ratios, [seq], zero) == (one, sum((theta ** j for j in range(d + 1)), zero)))
    pg_replays += 1

    for cap in (2, 6, 20):
        m = 10
        z = theta + Qsqrt2(F(1, 100))
        w = [z ** (-j) for j in range(m + 1)]
        seq2 = [[v] for v in w[1:] for _ in range(cap - 1)]
        seq2[0] = [w[0]] * (cap - 1) + seq2[0]
        seq2.append([w[-1]] * cap)
        a, o = replay_totals(cap, ratios, seq2, zero)
        require(a == (cap - 1) * sum(w[:-1], zero) + cap * w[-1])
        require(o >= (cap - 1) * sum(w[1:], zero) + cap * w[-1])
        pg_replays += 1

        f = Qsqrt2(F(1, 100))
        w = [theta ** (-j) for j in range(m + 1)]
        half = cap // 2
        seq3: list[list[Qsqrt2]] = []
        for v in w[1:]:
            seq3.append([f * v] * half + [v] * half)
            seq3.extend([[]] * (half - 1))
        seq3[0] = [w[0]] * half + seq3[0]
        seq3.append([w[-1]] * cap)
        a, o = replay_totals(cap, ratios, seq3, zero)
        require(a == half * f * sum(w[1:], zero) + cap * w[-1])
        require(o >= half * sum(w[1:], zero) + cap * w[-1])
        pg_replays += 1

    return {"pg_identities_passed": True, "pg_witnesses_passed": True, "pg_witness_replays": pg_replays}


def check_potential(cap: int, alphabet: tuple[int, ...]) -> tuple[int, int]:
    def at(q: tuple[int, ...], s: tuple[int, ...], i: int, t: int) -> int:
        # 9 * V_i, using 9r = 15, 9b = 6, 9c = 4.
        prefix, suffix = q[:i], q[i:]
        online = 15 * (sum(prefix) + sum(x - t for x in suffix if t < x))
        shadow = 9 * sum(sv - t for sv in s if t < sv)
        terms = [min(9 * t, 4 * t + 15 * x) for x in prefix]
        terms.extend(9 * min(sv, t) for sv in s)
        charge = sum(sorted(terms, reverse=True)[:i])
        return online + 6 * cap * t - shadow - charge

    @lru_cache(maxsize=None)
    def potential(q: tuple[int, ...], s: tuple[int, ...]) -> int:
        # Between consecutive breakpoints all terms inside H_i are affine,
        # so -H_i (and hence V_i) is concave; the unbounded ray is bounded below.
        values = []
        for i in range(len(q) + 1):
            points = {0, *s, *q[i:], *(3 * qv for qv in q[:i])}
            values.extend(at(q, s, i, t) for t in points)
        return min(values)

    def rule(q: tuple[int, ...], v: int) -> tuple[int, ...]:
        for j, x in enumerate(q):
            if 3 * x <= v:
                rem = q[:j] + q[j + 1 :]
                for k, y in enumerate(rem):
                    if 15 * y <= v:
                        rem = rem[:k] + rem[k + 1 :]
                        break
                return rem + (v,)
        if len(q) < cap:
            return q + (v,)
        y = min(q)
        if y >= v:
            return q
        j = q.index(y)
        return q[:j] + q[j + 1 :] + (v,)

    require(potential((), ()) == 0)
    states = 0
    events = 0
    for n in range(cap + 1):
        for q in product(alphabet, repeat=n):
            for m in range(cap + 1):
                for s in combinations_with_replacement(alphabet, m):
                    states += 1
                    old = potential(q, s)
                    for v in alphabet:
                        new = potential(rule(q, v), tuple(sorted(s + (v,))[-cap:]))
                        require(new >= old, ("arrival", q, s, v, old, new))
                        events += 1
                    h = q[0] if q else 0
                    sv = s[-1] if s else 0
                    after = potential(q[1:], s[:-1]) + 15 * h - 9 * sv
                    require(after >= old, ("service", q, s, old, after))
                    events += 1
    return states, events


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify the 5/3 FIFO potential and lower-bound witnesses.")
    ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON summary.")
    args = ap.parse_args()

    id_res = check_identities()
    wit_res = check_witnesses()
    pg_res = check_pg()

    alphabet = (1, 3, 5, 15, 16)
    per_b: dict[str, dict[str, int]] = {}
    total_states = 0
    total_events = 0
    for cap in (1, 2, 3, 4):
        states, events = check_potential(cap, alphabet)
        per_b[f"B{cap}"] = {"states": states, "events": events}
        total_states += states
        total_events += events

    summary = {
        "identities_passed": id_res["identities_passed"],
        "barrier_passed": id_res["barrier_passed"],
        "witnesses_passed": wit_res["witnesses_passed"],
        "witness_replays": wit_res["witness_replays"],
        "pg_identities_passed": pg_res["pg_identities_passed"],
        "pg_witnesses_passed": pg_res["pg_witnesses_passed"],
        "pg_witness_replays": pg_res["pg_witness_replays"],
        "alphabet": list(alphabet),
        "B1_states": per_b["B1"]["states"],
        "B1_events": per_b["B1"]["events"],
        "B2_states": per_b["B2"]["states"],
        "B2_events": per_b["B2"]["events"],
        "B3_states": per_b["B3"]["states"],
        "B3_events": per_b["B3"]["events"],
        "B4_states": per_b["B4"]["states"],
        "B4_events": per_b["B4"]["events"],
        "total_states": total_states,
        "total_events": total_events,
        "all_passed": True,
    }

    if args.json:
        print(json.dumps(summary, sort_keys=True))
    else:
        print("exact rational constant identities and sampled barrier checks passed")
        print(f"lower-bound witness replays passed ({wit_res['witness_replays']} checks)")
        print(f"exact Q(sqrt(2)) PG checks passed ({pg_res['pg_witness_replays']} witness replays)")
        for cap in (1, 2, 3, 4):
            row = per_b[f"B{cap}"]
            print(f"B {cap} states {row['states']} events {row['events']}")
        print(f"total states {total_states} total events {total_events}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
