# Input table of the certificates (moderate_field.md, section 8).  All numbers are choices: nothing in the proof depends
# on how they were found, because every inequality they must satisfy is tested by the programs.
from fractions import Fraction as Fr

G_CUTS = [Fr(k, 128) for k in (0, 13, 29, 45, 61, 77)]        # the g-ranges 0..4; the last cut is > 3/5
E_TAIL = "0.3"                                                # e of item 5.4
SIGMA_DEGREE = 8                                              # p of item 6.4
ORDER_H = 3                                                   # I of item 6.1
PARTS = [1, 2, 2, 2, 2]                                       # each g-range is cut into so many equal scalar boxes
ORDER_ZERO = 8                                              # J of item 6.1 for the boxes of Lemma 6.7

# finite mode sets of item 5.3 (rectangles a x b: m <= a, n <= b) and ring size N2
A = ([(20, 16)], 48)
B = ([(28, 22)], 64)
C = ([(36, 28)], 96)
D = ([(38, 34), (56, 8), (8, 50)], 120)
E = ([(52, 28), (76, 8), (20, 38)], 120)
F = ([(40, 36), (70, 8), (8, 60)], 140)
H = ([(64, 32), (90, 8), (24, 44)], 140)

# Ba, Bb: the piece of the field axis.  Eup: lambda_0(B) <= B + Eup on the piece.  even, odd: kappa for the five g-ranges
# (None: no deflation, Lemma 5.1(b)).  modes: mode set per g-range.  eta: 1/(half step) in B per g-range.  dg: 1/(step) in g.
# scalar: half width of the scalar boxes in B, M, order J for the boxes of Lemma 6.6, and r_0 of Lemma 6.7.


def piece(Ba, Bb, Eup, even, odd, modes, eta, dg, scalar):
    return dict(Ba=Fr(Ba), Bb=Fr(Bb), Eup=Eup, even=even.split(), odd=odd.split() if odd else [None] * 5, modes=modes, eta=eta, dg=dg,
                heta=Fr(scalar[0]), M=scalar[1], J=scalar[2], r0=scalar[3])


PIECES = [
    piece(0, 10, "19.9", "29 28 26 23 19", None, [A] * 5, [2] * 5, [128, 64, 64, 64, 64], ("1/2", 24, 5, "2e-7")),
    piece(10, 20, "11.4", "21 20 19 18 16", None, [A] * 5, [2] * 5, [128, 64, 64, 64, 64], ("1/2", 24, 5, "2e-7")),
    piece(20, 30, "5.88", "14 14 13 13 12", None, [A] * 5, [2] * 5, [128, 64, 64, 64, 64], ("1/2", 24, 5, "2e-7")),
    piece(30, 40, "2.70", "8.9 8.9 8.9 8.9 8.9", None, [B] * 5, [2] * 5, [128, 64, 64, 64, 64], ("1/2", 24, 5, "2e-7")),
    piece(40, 50, "1.10", "5.0 5.0 5.1 5.3 5.5", None, [B] * 5, [4] * 5, [128, 64, 64, 64, 64], ("1/2", 24, 5, "2e-7")),
    piece(50, 60, "0.408", "2.5 2.5 2.6 2.8 3.1", None, [B] * 5, [4] * 5, [128, 64, 64, 64, 64], ("1/2", 24, 5, "2e-7")),
    piece(60, 70, "0.139", "1.1 1.1 1.2 1.4 1.6", "3.6 3.6 3.7 3.9 4.2", [C] * 5, [4] * 5, [128, 64, 64, 64, 64], ("1/2", 32, 5, "1e-7")),
    piece(70, 80, "0.0445", "0.49 0.50 0.54 0.63 0.78", "1.7 1.7 1.8 2.0 2.2", [C] * 5, [4] * 5, [128, 64, 64, 64, 64], ("1/2", 32, 5, "1e-7")),
    piece(80, 90, "0.0136", "0.19 0.19 0.21 0.26 0.35", "0.76 0.78 0.83 0.94 1.1", [C] * 5, [4] * 5, [128, 64, 64, 64, 64], ("1/2", 32, 5, "1e-7")),
    piece(90, 100, "3.99e-3", "0.070 0.071 0.081 0.10 0.14", "0.31 0.32 0.35 0.41 0.52", [D, D, D, E, E], [8] * 5, [128, 64, 64, 64, 64], ("1/2", 32, 5, "1e-7")),
    piece(100, 108, "1.14e-3", "0.030 0.029 0.034 0.046 0.070", "0.14 0.15 0.16 0.20 0.27", [D, D, D, E, E], [8] * 5, [128, 64, 64, 64, 64], ("1/2", 40, 5, "1e-7")),
    piece(108, 116, "4.13e-4", "0.012 0.010 0.012 0.018 0.031", "0.067 0.067 0.076 0.096 0.13", [D, D, D, E, E], [8] * 5, [128, 64, 64, 64, 64], ("1/2", 40, 5, "1e-7")),
    piece(116, 120, "1.48e-4", "8.1e-3 7.9e-3 9.7e-3 0.013 0.023", "0.045 0.046 0.053 0.068 0.099", [F, F, F, H, H], [8] * 5, [256, 128, 128, 128, 128], ("1/4", 40, 5, "1e-7")),
    piece(120, 124, "8.78e-5", "5.0e-3 4.7e-3 5.9e-3 8.8e-3 0.015", "0.029 0.030 0.035 0.046 0.069", [F, F, F, H, H], [8] * 5, [256, 128, 128, 128, 128], ("1/4", 40, 5, "1e-7")),
    piece(124, 128, "5.22e-5", "3.2e-3 3.3e-3 4.1e-3 6.1e-3 0.011", "0.019 0.020 0.023 0.031 0.049", [F, F, F, H, H], [16, 16, 8, 8, 8], [256] * 5, ("1/4", 40, 5, "1e-7")),
    piece(128, 132, "3.09e-5", "1.9e-3 2.0e-3 2.5e-3 3.8e-3 7.3e-3", "0.012 0.013 0.015 0.021 0.034", [F, F, F, H, H], [16, 16, 8, 8, 8], [256] * 5, ("1/4", 40, 5, "1e-7")),
    piece(132, 136, "1.83e-5", "1.1e-3 1.2e-3 1.4e-3 2.3e-3 4.7e-3", "8.1e-3 8.5e-3 0.010 0.014 0.023", [F, F, F, H, H], [16, 16, 8, 8, 8], [256] * 5, ("1/4", 48, 6, "1e-7")),
    piece(136, "281/2", "1.08e-5", "5.6e-4 6.0e-4 7.2e-4 1.2e-3 2.8e-3", "4.9e-3 5.1e-3 6.1e-3 8.8e-3 0.015", [F, F, F, H, H], [16, 16, 8, 8, 8], [256] * 5, ("1/4", 48, 6, "1e-7")),
]

# the independent processes: (kind, piece, g-range, sector); g-range and sector are None for the scalar certificates
TASKS = [("gap", i, r, sec) for i in range(len(PIECES)) for r in range(5) for sec in ("even", "odd")]
TASKS += [("scalar", i, None, None) for i in range(len(PIECES))]


def task_name(task):
    kind, i, r, sec = task
    return "scalar_%02d" % i if kind == "scalar" else "gap_%02d_%d_%s" % (i, r, sec)
