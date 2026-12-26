"""Ball arithmetic for polynomials sum p[a,b] z^a zb^b on the regular right-angled octagon O.

Disc model, metric 4|dz|^2/(1-|z|^2)^2.  O is bounded by eight circles with centres at distance
2^(1/4) and radius sqrt(sqrt2-1); theta=0 is a side midpoint.  omega is the product of the eight
circle equations (1+|z|^2-2 c Re(z e^{-i pi s/4})), so it vanishes on the boundary of O.
"""
from flint import arb, acb, arb_poly, arb_mat, ctx
ctx.prec=240
N=220
r2=arb(2).sqrt(); cc=r2.sqrt()          # centre distance of side circles: 2^(1/4)
class P:
    def __init__(s,d=None,p=None):
        if p is None:
            m=max([a+N*b for a,b in d],default=0); l=[arb(0)]*(m+1)
            for (a,b),v in d.items(): l[a+N*b]=arb(v)
            p=arb_poly(l)
        s.p=p
    def __add__(s,o): return P(p=s.p+(o.p if isinstance(o,P) else arb(o)))
    __radd__=__add__
    def __sub__(s,o): return P(p=s.p-(o.p if isinstance(o,P) else arb(o)))
    def __neg__(s): return P(p=-s.p)
    def __mul__(s,o):
        if isinstance(o,P):
            assert s.deg()+o.deg()<N; return P(p=s.p*o.p)
        return P(p=s.p*arb(o))
    __rmul__=__mul__
    def items(s): return [((i%N,i//N),c) for i,c in enumerate(s.p.coeffs()) if not(c==0)]
    def deg(s): return max([max(k) for k,_ in s.items()],default=0)
    def dz(s): return P({(a-1,b):c*a for (a,b),c in s.items() if a>0} or {(0,0):0})
    def dzb(s): return P({(a,b-1):c*b for (a,b),c in s.items() if b>0} or {(0,0):0})
    def conj(s): return P({(b,a):c for (a,b),c in s.items()})
def rez(m,j=0): return P({(m+j,j):arb(1)/2,(j,m+j):arb(1)/2}) if m else P({(j,j):1})
one=P({(0,0):1}); X=P({(1,1):1})
w1=(one-X)*(one-X)                     # (1-|z|^2)^2 = 4/sigma
def lap(u): return w1*u.dz().dzb()     # hyperbolic Laplacian (1-|z|^2)^2 d dbar
def grad2(u,v): return (u.dz()*v.dzb()+u.dzb()*v.dz())*2   # euclidean grad u . grad v
def rhob(t):                            # boundary radius at angle t (side midpoint at t=0)
    q=cc*t.cos(); return q-(q*q-1).sqrt()
_J={}
def J(n,k):                             # int_octagon rho^n cos(k th) dxdy, k = 0 mod 8
    if (n,k) not in _J:
        f=lambda t,a: (t*k).cos()*rhob_c(t,a)**(n+2)
        _J[n,k]=16*acb.integral(f,0,arb.pi()/8,rel_tol=arb(2)**-150,abs_tol=arb(2)**-150).real/(n+2)
    return _J[n,k]
def rhob_c(t,a):
    q=t.cos()*cc; return q-(q*q-1).sqrt(analytic=a)
def integ(p,mass=False):               # int p dxdy  (mass: int p * 4/(1-rho^2)^2 dxdy)
    r=arb(0)
    for (a,b),c in p.items():
        if (a-b)%8==0: r+=c*(JM(a+b,abs(a-b)) if mass else J(a+b,abs(a-b)))
    return r
_M={}
def JM(n,k):
    if (n,k) not in _M:
        # inner: int_0^R rho^(n+1) 4/(1-rho^2)^2 d rho = 2 int_0^{R^2} s^(n/2) (1-s)^-2 ds ; series sum 2(j+1) s^(n/2+j+1)/(n/2+j+1)
        h=n//2; T=170
        cs=[arb(2*(j+1))/(h+j+1) for j in range(T)]
        def f(t,a):
            R=rhob_c(t,a); s=R*R; v=acb(0)
            for c in reversed(cs): v=v*s+c
            return v*s**(h+1)*(t*k).cos()
        v=16*acb.integral(f,0,arb.pi()/8,rel_tol=arb(2)**-150,abs_tol=arb(2)**-150).real
        s=r2-1
        tail=2*2*arb.pi()*2*s**(h+1+T)/(1-s)**2     # sum_{j>=T}2(j+1)/(h+j+1) s^.. <= 2 s^{h+1+T}/(1-s)
        _M[n,k]=v+arb(0,tail.abs_upper()) 
    return _M[n,k]
A=one+X
om=A*A; om4=om*om; om6=om4*om; om8=om4*om4
def powX(j): return P({(j,j):1})
omega=om8-om6*X*(256*8/(64*2*r2))+om4*powX(2)*40-om*powX(3)*(64/r2)+powX(4)*8-rez(8)*8
