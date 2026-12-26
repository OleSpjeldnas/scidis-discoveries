"""Exact rational dual certificate: spectral gap >= g implies  sum_k T_k/lambda_k <= B  (paper.md, proof, section 3)."""
import json,os,sys
from fractions import Fraction as Fr
from math import factorial
from flint import fmpq,fmpq_poly
HERE=os.path.dirname(os.path.abspath(__file__))
def poch(a,n):
    r=Fr(1)
    for i in range(n): r*=a+i
    return r
def F(p):                                          # crossing polynomial F_p(lambda), n=1
    out=fmpq_poly([0]); pr=fmpq_poly([1])
    for a in range(p-1):
        co=Fr(0)
        for b in range(p-1-a):
            c=p-2-a-b; co+=(-1)**a*poch(Fr(2+a),c)*poch(Fr(1-p),b)**2/(factorial(c)*poch(Fr(2-2*p),b)*factorial(b)*factorial(a)**2)
        out+=fmpq(co.numerator,co.denominator)*pr; pr*=fmpq_poly([a+a*a,1])
    return out
def positive(pol,g):                               # Sturm: pol>0 on [g,infinity)
    x=pol(fmpq_poly([g,1]))
    if x.coeffs()[0]<=0 or x.coeffs()[-1]<=0: return False
    ch=[x,x.derivative()]
    while True:
        r=divmod(ch[-2],ch[-1])[1]
        if r==0: break
        ch.append(-r)
    def var(v):
        v=[t for t in v if t!=0]; return sum((v[i]>0)!=(v[i+1]>0) for i in range(len(v)-1))
    return var([c.coeffs()[0] for c in ch])==var([c.coeffs()[-1] for c in ch])
def bound(d,g):
    P1=fmpq_poly([0]); P2=fmpq_poly([0]); B=fmpq(0); ok=True
    for p,a,b in zip(d['p'],d['a'],d['b']):
        a,b=[fmpq(Fr(t).numerator,Fr(t).denominator) for t in (a,b)]; s=1 if p%2==0 else -1; f=F(p); ok&=b>=0
        P1-=a*f; P2+=(a*(fmpq(1,2)+s)-b*s)*f; B+=a*f.coeffs()[0]
    return B,ok and positive(P1,g) and positive(P2*fmpq_poly([0,1])-1,g)
def main():
    d=json.load(open(os.path.join(HERE,'dual_certificate.json'))); g=Fr(d['gap']); g=fmpq(g.numerator,g.denominator)
    B,ok=bound(d,g); r1=ok and 3*B<fmpq(519866,10**6) and g<=fmpq(3838887,10**6)
    print(('PASS' if r1 else 'FAIL')+' gap >= 3.838887 implies phi = 3 sum T/lambda < 0.519866')
    r2=not bound(d,fmpq(38,10))[1]; print(('PASS' if r2 else 'FAIL')+' negative control: certificate rejected for gap 3.8')
    print('PROVED' if r1 and r2 else 'FAILED'); return r1 and r2
if __name__=='__main__': sys.exit(0 if main() else 1)
