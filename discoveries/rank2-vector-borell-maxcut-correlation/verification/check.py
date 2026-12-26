"""Independent monomial-moment proof check, using Fractions."""
from fractions import Fraction as F
from math import comb, factorial
b, D = F(3, 4), F(8, 25)
v = [100000, 38222, 22752, 14167, 9232, 6195, 4242, 2946, 2067, 1463, 1042]
N = len(v)
x = b*b
mu = [F(1)]
for j in range(2*N+1):
    mu.append(mu[-1]*F(2*j+1,2))
def lag(j):
    return [F((-1)**i*comb(j,i),factorial(i)) for i in range(j+1)]
def gram(i,j):
    return sum(a*c*(mu[k+l]+D*mu[k+l+1]) for k,a in enumerate(lag(i))
               for l,c in enumerate(lag(j)))
def B(i,j):
    return b**(i+j-2)*(gram(i,j)-gram(i,0)*gram(0,j)/gram(0,0))
rows = [sum(abs(B(i,j))*w for j,w in enumerate(v,1))/u for i,u in enumerate(v,1)]
tail = x**N/(1-x)*(1+3*D/5*(N+2+x/(1-x)))
assert b**6 < 4*D**2*(1-x)
assert max(rows) < F(983,1000) and tail < F(16,1000)
assert 32*F(3,4)**3/12 > 1
print("worst row", rows.index(max(rows))+1, max(rows), "tail", tail)
