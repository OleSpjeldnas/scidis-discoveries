# Verification Guide

Run from the discovery root directory (Python 3.8+, standard library only):

```sh
python3 verification/verify.py
```

The script loads `verification/k4_protocol.json` and emits a single JSON object verifying:

1. **Exhaustive $K_4$ fiber check:** enumerates all 64 labelled graphs on $\{0, 1, 2, 3\}$, verifies 56 message vectors, max fiber size 2, alphabet product $7 \cdot 2 \cdot 2 \cdot 2 = 56 < 64$, and the intersection-graph fiber criterion on every fiber.
2. **$\mathrm{TD}(4, q)$ structure:** checks exact single coverage of every cross-group pair and role-0 degree bound $\le \lceil q/4 \rceil$ for $q \in \{5, 7, 11, 13, 17, 19, 23, 25\}$.
3. **Composed simulation:** runs the full composed protocol on 60 pseudo-random graphs each for $q = 5$ ($n = 20$) and $q = 7$ ($n = 28$).
4. **Exact tail and length bound:** checks $7^{10000} < 2^{28074}$, computes exact `Fraction` tail constants $A = 39037/80000$ and $B = 209259/16000$, verifies $(0.489 - A)\cdot 12700 \ge B$, and checks exact $L(n) \le 0.489\,n$ for all $n \in [12700, 60000]$.
5. **Negative control:** merges two additional symbols of vertex $0$ (symbols `0` and `1`) and verifies that the fiber criterion fails (`negative_control_rejected: true`).
