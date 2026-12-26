"""Omega_B is a period matrix of the Bolza surface (paper.md, proof, 4.4). Exact arithmetic in Q(sqrt2, i).

Checks an integral symplectic M and a complex 2x2 matrix L with L(I,Omega_B)=(I,Omega_B)M, M^4=-1, and that L^2
is not scalar.
"""
import sys
from fractions import Fraction as Q
class K:                                                   # a+b*sqrt2+i(c+d*sqrt2)
    def __init__(s,a=0,b=0,c=0,d=0): s.v=tuple(map(Q,(a,b,c,d)))
    def __add__(s,o): return K(*[x+y for x,y in zip(s.v,o.v)])
    def __mul__(s,o):
        a,b,c,d=s.v; e,f,g,h=o.v
        return K(a*e+2*b*f-c*g-2*d*h, a*f+b*e-c*h-d*g, a*g+2*b*h+c*e+2*d*f, a*h+b*g+c*f+d*e)
    def __eq__(s,o): return s.v==o.v
def mul(A,B):
    return [[sum((A[i][k]*B[k][j] for k in range(1,len(B))),A[i][0]*B[0][j]) for j in range(len(B[0]))] for i in range(len(A))]
def main():
    ok=True
    def rep(name,cond):
        nonlocal ok; ok&=bool(cond); print(('PASS ' if cond else 'FAIL ')+name)
    t=Q(1,3); O=[[K(-t,0,0,2*t),K(t,0,0,t)],[K(t,0,0,t),K(-t,0,0,2*t)]]
    one,zero=K(1),K(0); Pi=[[one,zero]+O[0],[zero,one]+O[1]]
    M=[[-1,1,1,-1],[0,0,1,1],[-1,1,0,-1],[0,-1,0,1]]; MK=[[K(x) for x in r] for r in M]
    E=[[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]]; MT=[list(r) for r in zip(*M)]
    rep('M is integral symplectic',mul(mul(MT,E),M)==E)
    M2=mul(M,M); rep('M^4=-1',mul(M2,M2)==[[-int(i==j) for j in range(4)] for i in range(4)])
    PM=mul(Pi,MK); L=[r[:2] for r in PM]                     # (I,Omega)M = L(I,Omega)
    rep('L(I,Omega_B)=(I,Omega_B)M',mul(L,Pi)==PM)
    L2=mul(L,L); rep('L^2 is not scalar',not(L2[0][1]==zero and L2[1][0]==zero and L2[0][0]==L2[1][1]))
    O2=[[O[0][0]+K(Q(1,50)),O[0][1]],[O[1][0],O[1][1]]]; P2=[[one,zero]+O2[0],[zero,one]+O2[1]]; PM=mul(P2,MK)
    rep('negative control: perturbed matrix rejected',mul([r[:2] for r in PM],P2)!=PM)
    print('PROVED' if ok else 'FAILED'); return ok
if __name__=='__main__': sys.exit(0 if main() else 1)
