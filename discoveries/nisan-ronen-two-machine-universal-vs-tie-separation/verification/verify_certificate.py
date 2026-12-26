"""Independent exact replay of the certificate, plus random/vertex evaluation and a negative control (V+1/1000)."""
import json, random, sys
from fractions import Fraction as Fr
c=json.load(open(sys.argv[1])); g=[Fr(x) for x in c["g"]]; V=Fr(c["V"])+(Fr(1,1000) if "--negative" in sys.argv else 0); w={tuple(map(int,k.split(","))):Fr(v) for k,v in c["w"].items()}
R=len(g); assert sum(w.values())==1 and min(w.values())>=0 and all(g[i]*g[R-1-i]==1 for i in range(R))
def val(F): return sum(v*(1+(1-F[i])/g[i]+g[j]*F[j]-(1+min(1/g[i],g[j]))*(1-F[i])*F[j]) for (i,j),v in w.items())
d=R+1; F=lambda p:[sum(p[k+1:]) for k in range(R)]
e=lambda r:[Fr(int(i==r)) for i in range(d)]
# recover the quadratic form on the simplex by polarisation
D=[val(F(e(r))) for r in range(d)]
B=[[ (4*val(F([(a+b)/2 for a,b in zip(e(r),e(s))]))-D[r]-D[s])/2 if r!=s else D[r] for s in range(d)] for r in range(d)]
N=[[Fr(x) for x in r] for r in c["N"]]; assert all(x>=0 for r in N for x in r)
S=[[B[r][s]-V-N[r][s] for s in range(d)] for r in range(d)]; ok=True
for k in range(d):
    if S[k][k]<=0: ok=False;break
    for i in range(k+1,d):
        m=S[i][k]/S[k][k]
        for j in range(k,d): S[i][j]-=m*S[k][j]
random.seed(2); lo=min(val(sorted([Fr(random.randint(0,50),50) for _ in range(R)],reverse=True)) for _ in range(3000))
print("certified" if ok else "NOT certified","V=",V,"min over 3000 random rules=",float(lo)); sys.exit(0 if ok else 1)
