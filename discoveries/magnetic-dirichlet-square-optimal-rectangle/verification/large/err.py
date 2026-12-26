# Double precision with a running error bound (Appendix B of large_field.md).
# An object of class Fl is a pair (v, e): v is the computed double (or array, real or complex), e >= 0 a bound of |x - v|, where x is the exact value of
# the same expression in the same inputs. e is None if v is itself the exact input. Every operation below returns such a pair (Lemma B.1).
# Plain Python numbers and arrays met by an operation are exact inputs. numpy functions do not accept Fl objects, so nothing can lose its bound silently.
# Comparisons of inexact numbers are refused; programs compare exact numbers (ub, lb) or use less().
import numpy as np
np.seterr(divide="raise", over="raise", invalid="raise", under="ignore")
U = 2.0**-53                    # unit roundoff
K = 1 + 2.0**-44                # covers the rounding of e itself (fewer than 200 operations per formula)
ETA = 2.0**-50                  # (M2): relative error of exp, expm1, log; absolute error of sin, cos
TINY = 1e-280                   # covers underflow in v and in e (each at most 1e-300)


class RoundingError(ValueError):
    """an error bound is too large for the operation, or a number is not finite"""


def check(cond, what):
    if not cond: raise RoundingError(what)


def _pair(x):
    if isinstance(x, Fl): return x.v, x.e
    if isinstance(x, (bool, int, float, complex, np.number, np.bool_)): return x, None
    if isinstance(x, np.ndarray) and x.dtype.kind in "bifc": return x, None
    raise TypeError(f"no exact number: {type(x)}")


def _z(e): return 0. if e is None else e
def _isbool(v): return isinstance(v, (bool, np.bool_)) or (isinstance(v, np.ndarray) and v.dtype == bool)
def _cplx(v): return np.iscomplexobj(v)


def _join(x, y):
    """the complex array x+iy without any arithmetic"""
    x, y = np.broadcast_arrays(x, y); w = np.empty(x.shape, complex); w.real = x; w.imag = y; return w


class Fl:
    __slots__ = ("v", "e")
    __array_ufunc__ = None

    def __init__(s, v, e=None): s.v, s.e = v, e

    # ---- arithmetic
    def __add__(a, b): (p, q), (r, t) = _pair(a), _pair(b); v = p + r; return Fl(v, (_z(q) + _z(t) + U * np.abs(v)) * K + TINY)
    def __sub__(a, b): (p, q), (r, t) = _pair(a), _pair(b); v = p - r; return Fl(v, (_z(q) + _z(t) + U * np.abs(v)) * K + TINY)
    def __rsub__(a, b): return Fl(*_pair(b)) - a
    def __neg__(a): return Fl(-a.v, a.e)

    def __mul__(a, b):
        (p, q), (r, t) = _pair(a), _pair(b)
        if _isbool(r): return Fl(p * r, None if q is None else q * r)                                   # a mask: exact
        v = p * r; e = (3 * U if _cplx(p) and _cplx(r) else U) * np.abs(v)
        if q is not None: e = e + np.abs(r) * q
        if t is not None: e = e + np.abs(p) * t
        if q is not None and t is not None: e = e + q * t
        return Fl(v, e * K + TINY)
    __radd__ = __add__; __rmul__ = __mul__

    def __truediv__(a, b):
        (p, q), (r, t) = _pair(a), _pair(b); c = 1; small = TINY
        if _cplx(r):                                                                                    # p conj(r)/|r|^2
            d = r.real * r.real + r.imag * r.imag; check(np.all(d > 1e-90), "division"); w = p * np.conj(r); v = _join(w.real / d, w.imag / d); c = 7; small = 1e-200
        elif _cplx(p): v = _join(p.real / r, p.imag / r)
        else: v = p / r
        w = np.abs(v); m = np.abs(r); e = c * U * w
        if t is not None: check(np.all(m > 2 * t), "division"); m = m - t; e = e + w * (t / m + 1e-290)
        if q is not None: e = e + q / m
        return Fl(v, e * K + small)

    def __rtruediv__(a, b): return Fl(*_pair(b)) / a

    def __pow__(a, n):
        """integer powers by repeated multiplication"""
        k = int(n); check(k == n, "power")
        if k < 0: return 1 / a**(-k)
        if k == 0: return Fl(np.ones_like(a.v))
        w = a; r = None
        while True:
            if k & 1: r = w if r is None else r * w
            k >>= 1
            if not k: return r
            w = w * w

    def __abs__(a):
        if not _cplx(a.v): return Fl(np.abs(a.v), a.e)
        x, y = a.v.real, a.v.imag; v = np.sqrt(x * x + y * y); return Fl(v, (_z(a.e) + 3 * U * v) * K + 1e-140)

    # ---- structure (exact)
    def _f(a, f): return Fl(f(a.v), None if a.e is None else f(np.broadcast_to(a.e, np.shape(a.v))))
    def __getitem__(a, i): return a._f(lambda x: x[i])
    def ravel(a): return a._f(np.ravel)
    @property
    def T(a): return a._f(np.transpose)
    @property
    def shape(a): return np.shape(a.v)
    @property
    def real(a): return Fl(a.v.real, a.e)
    def conj(a): return Fl(np.conj(a.v), a.e)

    # ---- reductions
    def sum(a, axis=None):
        """any order of summation: error <= (n-1)U/(1-(n-1)U) times the sum of the moduli"""
        v = a.v.sum(axis); n = a.v.size if axis is None else a.v.shape[axis]; check(n < 1e7, "length of a sum")
        return Fl(v, (_z(None if a.e is None else np.broadcast_to(a.e, a.v.shape).sum(axis)) + n * U * np.abs(a.v).sum(axis)) * (1 + 4 * n * U) * K + TINY)

    def max(a, initial=None):
        """the maximum; an entry is replaced by at most its own error"""
        kw = {} if initial is None else {"initial": initial}
        return Fl(a.v.max(**kw), None if a.e is None else np.broadcast_to(a.e, a.v.shape).max(initial=0.))

    # ---- comparisons: exact numbers only
    def _ex(a, b):
        (p, q), (r, t) = _pair(a), _pair(b)
        if q is not None or t is not None: raise TypeError("comparison of inexact numbers")
        return p, r
    def __lt__(a, b): p, r = a._ex(b); return p < r
    def __le__(a, b): p, r = a._ex(b); return p <= r
    def __gt__(a, b): p, r = a._ex(b); return p > r
    def __ge__(a, b): p, r = a._ex(b); return p >= r
    def __bool__(a): raise TypeError("truth value of a number")
    def __float__(a): raise TypeError("conversion would lose the error bound; use ub, lb or .v")
    __hash__ = None
    def __eq__(a, b): raise TypeError("equality")


def X(v):
    """exact input"""
    if isinstance(v, np.ndarray): check(np.all(np.isfinite(v)), "finite"); return Fl(v)
    v = np.float64(v); check(np.isfinite(v), "finite"); return Fl(v)


def ub(a):
    """an exact double >= the number"""
    a = a if isinstance(a, Fl) else X(a); check(not _cplx(a.v), "order"); v = a.v if a.e is None else np.nextafter(a.v + a.e, np.inf)
    check(np.all(np.isfinite(v)), "finite"); return Fl(v)


def lb(a):
    """an exact double <= the number"""
    return -ub(-a)


def less(a, b):
    """True only if a < b for the exact values (entrywise for arrays: all)"""
    return bool(np.all(ub(a).v < lb(b).v))


def widen(a, r):
    """the same value with the additional uncertainty r >= 0 (an upper bound)"""
    return Fl(a.v, (_z(a.e) + ub(r).v) * K + TINY)


# ---- functions
def maximum(a, b): (p, q), (r, t) = _pair(a), _pair(b); return Fl(np.maximum(p, r), None if q is None and t is None else np.maximum(_z(q), _z(t)))
def minimum(a, b): (p, q), (r, t) = _pair(a), _pair(b); return Fl(np.minimum(p, r), None if q is None and t is None else np.maximum(_z(q), _z(t)))
def clip(a, p, q): return minimum(maximum(a, p), q)
def where(c, a, b): (p, q), (r, t) = _pair(a), _pair(b); return Fl(np.where(c, p, r), None if q is None and t is None else np.where(c, _z(q), _z(t)))
def stack(xs): return Fl(np.array([_pair(x)[0] for x in xs]), np.array([_z(_pair(x)[1]) for x in xs]))
def outer(a, b): return a[:, None] * b[None, :]


def sqrt(a):
    """square root of a number known to be >= 0: |sqrt x - sqrt v| <= min(e/sqrt v, sqrt e)"""
    p, q = _pair(a); check(np.all(p >= -_z(q)), "square root"); p = np.maximum(p, 0.); v = np.sqrt(p); e = U * v
    if q is not None: e = e + np.minimum(q / np.maximum(v, 1e-140), np.sqrt(q) * K)
    return Fl(v, e * K + 1e-140)                                                                        # 1e-140: for v < 1e-140 and q < 1e-280


def _small(q): check(np.all(q <= 1e-3), "exponent"); return q * (1 + q)                                 # >= e^q - 1


def exp(a):
    p, q = _pair(a); d = 0. if q is None else _small(q)
    if not _cplx(p): check(np.all(p < 600), "exponent"); v = np.exp(p); return Fl(v, v * (d + ETA) * (1 + 8 * ETA) * K + TINY)
    check(np.all(np.abs(p.imag) < 1000), "exponent"); m = np.exp(p.real)
    return Fl(_join(m * np.cos(p.imag), m * np.sin(p.imag)), m * (d + 3 * ETA) * (1 + 8 * ETA) * K + TINY)


def expm1(a): p, q = _pair(a); v = np.expm1(p); return Fl(v, ((v + 1) * (1 + 8 * ETA) * (0. if q is None else _small(q)) + ETA * np.abs(v) + 4 * ETA * _z(q)) * K + TINY)
def log(a): p, q = _pair(a); check(np.all(p > 2 * _z(q)), "logarithm"); v = np.log(p); return Fl(v, (_z(q) / (p - _z(q)) + ETA * np.abs(v)) * K + TINY)
def cos(a): p, q = _pair(a); check(np.all(np.abs(p) < 1000), "angle"); return Fl(np.cos(p), (_z(q) + ETA) * K)
def sin(a): p, q = _pair(a); check(np.all(np.abs(p) < 1000), "angle"); return Fl(np.sin(p), (_z(q) + ETA) * K)
def hypot(a, b): return sqrt(a * a + b * b)


def dot(m, x):
    """m @ x for a matrix m and a vector x of exact nonnegative doubles; any order, fused operations allowed"""
    check(x.e is None and x.v.min() >= 0, "vector")
    with np.errstate(all="ignore"): v = m @ x.v                                                         # BLAS may set spurious flags; the result is checked
    check(np.all(np.isfinite(v)), "finite"); return Fl(v, (m.shape[-1] + 2) * U * v * K + TINY)


pi = Fl(np.float64(np.pi), 1.3e-16)                                                                      # |pi - double| < 1.23e-16
