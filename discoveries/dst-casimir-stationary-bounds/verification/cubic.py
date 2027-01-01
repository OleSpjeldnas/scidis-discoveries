"""Exact check of the cubic certificate. Uses Python 3 standard library only."""
from fractions import Fraction as F
from itertools import combinations_with_replacement

def cubic(v):
    a, b, c, e = v
    unit = sum(v)
    z = 21*unit + F(63,2)*a
    k = 63*b
    s = k + 63*c
    N = 6*unit + 2*z + s
    T = F(1,2)*(N+k-5*unit)
    M = N-F(3,2)*unit+F(1,2)*s
    L = z+7*unit-k
    Y = F(1,5)*(4*unit+k)
    X = F(2,5)*N+Y
    g, j = F(14, 25), F(9, 25)
    D = (2*z - 42*unit - 2*(k*g+F(28,5)*unit) + k*g*g + s*j*j
         + 2*(F(1,80)*(4*N+8*unit)+F(1,25)*k)
         - F(2,11)*(F(9,10)*X-F(81,400)*N)
         - (Y/10-F(1,400)*N) - F(16,25)*unit)
    C = N+2*z-12*unit+F(1,5)*(k-4*unit)
    return C*C*L-2*D*(T*T+M*M+(z-unit)*L)

# Each ordered pair ij replaces variable i by i+j. Its sibling ji
# covers the other half of the current nonnegative orthant.
splits = {"": "ab", "ab": "ab", "ab ab": "ab", "ab ab ab": "ac",
          "ab ab ab ca": "bc", "ab ab ba": "ac", "ab ba": "ab",
          "ab ba ab": "ab", "ab ba ab ab": "ab"}

def plus(*vectors):
    return tuple(map(sum,zip(*vectors)))

def verify(path, rays):
    if path in splits:
        ij = splits[path]
        for word in (ij, ij[::-1]):
            i,j = map("abce".index,word)
            new = list(rays)
            new[j] = plus(rays[i], rays[j])
            verify((path+" "+word).strip(),new)
        return
    # Polarization: the third finite difference at zero is the
    # coefficient of the corresponding monomial times its index factorials.
    coeffs = []
    for x,y,z in combinations_with_replacement(rays,3):
        p = (cubic(plus(x,y,z))-cubic(plus(x,y))-cubic(plus(x,z))
             -cubic(plus(y,z))+cubic(x)+cubic(y)+cubic(z))
        if p <= 0:
            raise ArithmeticError((path,x,y,z,p))
        coeffs.append(p)
    print(path, len(coeffs), "positive, min third difference", min(coeffs))

if __name__ == "__main__":
    verify("", [tuple(int(i==j) for i in range(4)) for j in range(4)])
