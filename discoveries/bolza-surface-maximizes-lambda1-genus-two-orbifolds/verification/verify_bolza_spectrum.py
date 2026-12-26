"""lambda_1(Bolza) = lambda* , the first Dirichlet eigenvalue of the right-angled octagon O, and an enclosure.

Checks (paper.md, proof, section 2): (a) residual enclosure of a D8-invariant Dirichlet eigenvalue of O;
(b) the second D8-invariant Dirichlet eigenvalue of O exceeds 6.28; (c) the two mixed problems A and C
have lowest eigenvalue >= 3.9; (d) the Neumann eigenvalue of the (2,3,8) triangle exceeds 10.
"""
import json,os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from octagon import *
import barta
HERE=os.path.dirname(os.path.abspath(__file__))
def eigenfunction():
    d=json.load(open(os.path.join(HERE,'eigenfunction.json'))); D=d['D']; f=P({(0,0):0})
    bs=[(j,k) for k in range(D//8+1) for j in range((D-8*k)//2+1)]
    assert len(bs)==len(d['c'])
    for c,(j,k) in zip(d['c'],bs): f=f+rez(8*k,j)*arb(c)
    return omega*f,arb(d['lam'])
def main():
    ok=True
    def rep(name,cond):
        nonlocal ok; ok&=bool(cond); print(('PASS ' if cond else 'FAIL ')+name)
    f,lam=eigenfunction(); r=lap(f)+f*lam
    nf=integ(f*f,True); rr=integ(r*r,True); eps=(rr.abs_upper()/nf.abs_lower())
    eps=arb(eps).sqrt()
    rep('octagon residual < 5e-9',eps<arb('5e-9'))
    rep('eigenvalue enclosure [3.83888725,3.83888727]',lam-eps>arb('3.83888725') and lam+eps<arb('3.83888727'))
    # second invariant eigenvalue: min(j_{0,2},j_{4,1})^2 / (rho_v^2 * 4/(1-rho_v^2)^2), rho_v^2 = sqrt2-1
    # J_0 is positive on [0,2.38], decreasing on [2.375,2.435], negative on [2.43,5.51]; J_4 is positive on (0,4.4] (alternating series) and is checked on [4.4,5.51].
    J0=lambda x:arb(x).bessel_j(arb(0))
    pos=all(J0(arb(2*i+1,1)*arb('0.005'))>0 for i in range(238)); 
    der=(arb('2.405')+arb(0,'0.03')).bessel_j(arb(1))>0          # J_0'=-J_1 on [2.375,2.435]
    neg=all(J0(arb('2.43')+arb(2*i+1,1)*arb('0.0025'))<0 for i in range(560))      # [2.43,5.23]
    neg=neg and J0('5.51')<0 and all((arb('5.2')+arb(2*i+1,1)*arb('0.0025')).bessel_j(arb(1))<0 for i in range(62))  # increasing on [5.2,5.51]
    rep('J_0 has exactly one zero in (0,5.51]',pos and der and neg)
    rep('J_4 has no zero in (0,5.51]',all((arb('4.4')+arb(2*i+1,1)*arb('0.0025')).bessel_j(arb(4))>0 for i in range(222)))
    rv=r2-1; second=arb('5.51')**2/(rv*4/(1-rv)**2)
    rep('second invariant Dirichlet eigenvalue > 6.28',second>arb('6.28'))
    for name,mu in (('A','8.6'),('C','5.6')):
        a=barta.check(name); b=barta.check(name,arb(mu))
        rep(f'mixed problem {name}: eigenvalue >= 3.9 (boxes {a[1]})',a[0])
        rep(f'negative control {name}: mu={mu} rejected',not b[0])
    ctx.prec=240
    c=1/arb(3).sqrt()*(1+r2)                        # cosh(hypotenuse)=cot(pi/3)cot(pi/8)
    R2=(c-1)/(c+1)                                  # tanh^2(c/2)
    rep('(2,3,8) triangle: Neumann eigenvalue > 10',(1-R2)**2*arb.pi()**2/(4*R2)>10)
    print('PROVED' if ok else 'FAILED'); return ok
if __name__=='__main__': sys.exit(0 if main() else 1)
