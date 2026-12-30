# Finite verification

From the package root run `python3 -I verification/verify_all.py` with Python 3.9 or later. Only the standard library is used. Assertions are required. Success prints one line.

    PASS: shifts, four-cycles, field projections, clipped DP, forests, vectors, wedges, greedy coverage

* T1 checks equal four-term sums, a failing linear alternative, telescoping witnesses, fourth traces and assignment counts on seeded finite columns. Short distinct offsets isolate clipping and projection from the large power-sum map. Exact prefix-grid optima for the four three-row examples are 72, 76, 74 and 72.
* T1 and T2 check all three-row laws at primes 5 and 7, their pair and singleton marginals and Vandermonde moments. Disjoint triples exist only at 7 in these tests. T2 also enumerates signed simple cycles through six rows and checks the five-row numerical lower bound.
* T3 checks seeded vector identities, exact rational constants for the 1.96 estimate, 43,554 small metric or pseudometric triples and greedy coverage against every permitted comparison path on short words. The greedy check enumerates paths instead of using a grid optimizer.

These are finite consistency tests. They neither establish asymptotic results nor certify ETH, priority, the probabilistic existence argument or every algorithmic case.
