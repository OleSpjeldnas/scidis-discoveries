"""Omitted Fourier terms of phi and the region y2>=10 (paper.md, proof, section 4), in ball arithmetic."""
import math,sys
from flint import arb,ctx
ctx.prec=100
N0=40
def ctilde(M):                                     # (theta_2-theta_3)(8 tau)/eta(4 tau)^6 = sum c(m) q^m, exact integers
    N=M+2; p=[1]+[0]*(N-1); t=[0]*N
    for n in range(1,N//4+1):
        for _ in range(6):
            for i in range(4*n,N): p[i]+=p[i-4*n]
    for k in range(math.isqrt(N)+1):
        if k*k<N: t[k*k]+=(1 if k%2 else -1)*(2 if k else 1)
    nz=[(j,x) for j,x in enumerate(t) if x]
    return [sum(x*p[i-j] for j,x in nz if j<=i) for i in range(N)]      # index m+1
def term(Q2,m,c):                                  # |x|<=exp(-sqrt3 pi Q), Q=Q2/2=k+l-|b|/2; det Y>=9/16
    a=arb(3).sqrt()*arb.pi()*Q2/2; q=(-a).exp()
    return abs(c)*(20/(9*arb.pi()**2)*q*(1+a)+abs(m)*q)/(1-q)
def main():
    ok=True
    def rep(n,c):
        nonlocal ok; ok&=bool(c); print(('PASS ' if c else 'FAIL ')+n)
    c=ctilde(N0*N0+1); rep('c = -1,2,0,0,-8,12,...',c[:6]==[-1,2,0,0,-8,12])
    kept=1; om=arb(0); tot=arb(0); clear=True
    for k in range(N0+1):
        for l in range(N0+1-k):
            if k==l==0: continue
            B=math.isqrt(4*k*l+1)
            for b in range(-B,B+1):
                m=4*k*l-b*b
                if c[m+1]==0: continue
                t=term(2*(k+l)-abs(b),m,c[m+1]); tot+=t
                if t>arb('1.0001e-8'): kept+=1; clear&=k<=12 and l<=12 and m<=120
                else: om+=t; clear&=bool(t<arb('0.9999e-8'))
    # k+l=N>N0: |c(m)|<=exp(2 pi Q/sqrt3), Q>=N/2, term<=2Q^2 exp(-pi Q/sqrt3); ratio of consecutive N below 1/2
    n=N0+1; f=lambda n:(n+1)*(2*n+1)*arb(n*n)/2*(-arb.pi()*n/(2*arb(3).sqrt())).exp()
    rep('ratio of the bounds for consecutive N below 1/2',f(n+1)/f(n)<0.5)
    inf=2*f(n); y=arb(3).sqrt()/(8*arb(n)/2)
    pre=(4*y)**3/(2*y).sqrt()*(1+4*(-arb.pi()/(2*y)).exp())/(1-2*(-arb.pi()/(2*y)).exp())**6
    rep('majorant prefactor below 1/2',pre<0.5)
    Q=arb(n)/2; rep('term majorant',(20/(9*arb.pi()**2)*(1+arb(3).sqrt()*arb.pi()*Q)+4*Q*Q/3)/(1-(-Q).exp())<2*Q*Q)
    rep('list of 282 kept terms is unambiguous',clear and kept==282)
    rep('omitted terms < 1e-6',om+inf<arb('1e-6'))
    T=tot+inf; ln2=arb(2).log(); s=arb.pi()/6; d2=arb(5)-arb(3).sqrt()/2
    rep('all terms with (k,l)!=0 < 0.7',T<0.7)
    kf=30*(-9*arb.pi()).exp()*T; lf=(1+arb.pi()*d2)*(-arb.pi()*d2).exp()*T
    rep('y2>=10, y1<=5: phi>0.52',s*(10-arb(15)/4)-ln2-T>0.52)
    rep('y2>=10, y1>=5: phi>0.52',s*arb(10)/4-ln2-kf-lf>0.52)
    print('PROVED' if ok else 'FAILED'); return ok
if __name__=='__main__': sys.exit(0 if main() else 1)
