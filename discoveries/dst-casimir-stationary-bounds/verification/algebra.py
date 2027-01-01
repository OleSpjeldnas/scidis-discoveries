"""Exact algebra behind C1, including both signs of (4) and the checker bridge."""
import sys
sys.dont_write_bytecode = True
from itertools import combinations_with_replacement
from math import factorial, prod
import sympy as sp
import cubic

R = sp.Rational
half = R(1, 2)

def zero(expr):
    residual = sp.factor(expr)
    if residual != 0:
        raise ArithmeticError(residual)

def same(left, right):
    for a, b in zip(left, right, strict=True):
        zero(a-b)

# Input: DST (4.15)-(4.16) after removal of the exact mode. H denotes L_v.
X,Y,U,H,F,W,Z,q,o,chi = sp.symbols("X Y U H F W Z q omega chi", positive=True)
b,n1,n2,G,x,y,w,D = sp.symbols("b n1 n2 G x y w D")
ell = 8*q/(U*H*F*Z)
Q = ell**2/4
volume5 = U*H*F*W*Z
pref = Q/(X*Y*volume5)
raw = ((4*F/(X*Y)-ell)**2 + ell**2*(x*x+y*y+w*w)
       + (q*n1/(X*H*W*Z)-ell*w*x)**2
       + (q*n2/(Y*U*W*Z)+ell*w*y)**2
       + (q*(G+16*b*b)/(X*Y*F*Z)-ell*x*y)**2)/4 \
       + 2*o*q/Z*(1/(3*(X*U)**2)+16*b*b/(X*Y)**2)-chi*D
r0 = 4*F/(X*Y*ell)
B10,B20 = q*n1/(X*H*W*Z*ell),q*n2/(Y*U*W*Z*ell)
K = 16*q/(X*Y*F*Z*ell)
B30 = K*(G+16*b*b)/16
P = 32*o*q/(Z*X**2*Y**2*Q)
p0 = 2*o*q/(3*Z*X**2*U**2*Q)
B1,B2,B3,r,p,t,d,h = sp.symbols("B1 B2 B3 r p t d h")
u,v,c = B1-w*x,B2+w*y,B3-x*y
S1,S2 = x*x+u*u,y*y+v*v
A = (1-r)**2+w*w+p
f = A+t+S1+S2+c*c-d
fields = {r:r0, B1:B10, B2:B20, B3:B30, p:p0, t:P*b*b, d:chi*D/Q}
zero(raw-Q*f.xreplace(fields))
zero(sp.diff(raw,b)/Q-2*b*(P+2*K*(B30-x*y)))
zero(P-2*K*o*r0)
zero(K-4*q*r0/(F**2*Z))
zero(n2-sp.sqrt(3/(2*o*q**5))*F*U**2*Z**R(3,2)/r0*volume5*Q*sp.sqrt(p0)*B20)
zero(n1*n2-2*F*U*H*W*Z**2/(q**3*r0)*volume5*Q*B10*B20)
print("DST bracket, wall derivative and flux eliminations passed")

# Single summand. All log derivatives are unchanged by the fixed constant.
ju,jv,jz,jt,js,tau = sp.symbols("ju jv jz jt js tau")
l = W*js
ft = F*(jt-tau*js)+w*l
length2 = (U*ju)**2+(H*jv)**2+(Z*jz)**2+ft**2+l**2
rho = sp.Symbol("rho", positive=True)
kap = sp.Symbol("kappa")
constant = kap**2*sp.gamma(R(11,2))/sp.pi**R(11,2)
term = 256*constant/2*rho**(-R(11,2))
zero(term-128*constant*rho**(-R(11,2)))
slope = sp.cancel(sp.diff(term,rho)/term)
curvature = sp.cancel(sp.diff(term,rho,2)/term)
def euler(expr, speeds):
    return sum(speed*z*sp.diff(expr,z) for z,speed in speeds.items())
def weight(expr, speeds):
    return sp.cancel(euler(expr,speeds)/expr)
def winding(speeds):
    return slope.subs(rho,length2)*euler(length2,speeds)
au,av = (U*ju)**2/length2, (H*jv)**2/length2
mf = 11*(ft**2+l**2)/length2
dw = slope.subs(rho,length2)*sp.diff(length2,w)
zero(winding({U:1})+11*au)
zero(winding({H:1})+11*av)
zero(winding({F:1,W:1})+mf)
for sign in (-1,1):
    zero(mf/2-sign*dw-11*(ft+sign*l)**2/(2*length2))
print("Single-winding directional derivatives and both signed squares passed")

# Fields have fixed b except along the separate wall path.
def rates(speeds, logD):
    out = {z:weight(value,speeds) for z,value in fields.items()}
    out[d] += logD
    out.update({x:speeds.get(x,0), y:speeds.get(y,0)})
    return out

def derivative(speeds, logD=0):
    return weight(pref,speeds)*h+euler(f,rates(speeds,logD))

ray = dict(zip((X,Y,U,H,F,W,Z,x,y),[-R(5,6)]*2+[-R(1,3)]*5+[half]*2))
I = {X:-R(33,100),Y:R(13,100),U:-R(3,20),H:-R(1,20),x:R(9,50),y:-R(9,50)}
J = {X:-half,Y:-half,x:half,y:half}
zero(winding(ray)-R(11,3))
zero(winding(J))
def block(speeds, logD):
    a = rates(speeds,logD)
    same([a[B1],a[B2],a[B3]],[a[x],a[y],a[x]+a[y]])
    return [weight(pref,speeds),a[r],a[p],2*a[x],2*a[y],2*a[B3],a[d],a[t]]
same(block(ray,R(11,3)),[6,0,0,1,1,2,1,1])
g,m = R(14,25),R(9,25)
same(block(I,0),[R(4,5),0,g,m,-m,0,-R(2,5),0])
same(block(J,0),[1,1,1,1,1,2,0,2])
ray_eq = derivative(ray,R(11,3))
zero(ray_eq-(6*h+S1+S2+t-d+2*c*c))
zero(d-S1-S2-t-2*c*c-6*h+ray_eq)
zero(A-c*c-7*h-(f-h)+ray_eq)
lam = sp.Symbol("lam",positive=True)
b_sq = c/K/lam-(c/K-b*b)
zero(b_sq.subs(lam,1)-b*b)
wall = lam**6*(A+lam*(S1+S2+P*b_sq-d)+lam**2*(c-K*b*b+K*b_sq)**2)
zero(wall.subs(lam,1)-f.subs(t,P*b*b))
# For a sum of powers 6 and 7, (E-6)(E-7) vanishes. E is d/d log lambda.
def E(expr):
    return lam*sp.diff(expr,lam)
zero(E(E(wall))-13*E(wall)+42*wall)
print("Ray, i and j weights, (1), and the nonzero-wall curvature passed")

dx,dy = sp.diff(f,x)/2,sp.diff(f,y)/2
same([dx,dy],[x-w*u-y*c,y+w*v-x*c])
zero(B1*u+B3*c-S1-c*c+x*dx)
zero(B2*v+B3*c-S2-c*c+y*dy)
fx,fy = derivative({X:1}),derivative({Y:1})
Rr = r*(1-r)
zero(fx/2-(Rr-p-t-S1-c*c-h/2)-x*dx)
zero(fy/2-(Rr-t-S2-c*c-h/2)-y*dy)
zero((fx-fy)/2-(S2-S1-p)-x*dx+y*dy)
mu,mh,mfw = sp.symbols("mu mh mfw")
zero(derivative({H:1},-mh)+fy-(mh*d-4*h-2*d+2*p))
zero((4*h+2*d-2*p).subs({d:S1+S2+t+2*c*c+6*h,p:S2-S1})
     -(4*S1+4*c*c+16*h+2*t))
N,z,s,k,m2 = sp.symbols("N z s k m2")
T,L = (N+k-5)/2,z+7-k
N0 = 6+2*z+s
# Keep the squares as independent blocks. Check all cancellations before scaling.
zero((N-6-2*z-s).subs({N:d/h,z:c*c/h,s:(S1+S2)/h})+ray_eq.subs(t,0)/h)
zero((s-k).subs({s:(S1+S2)/h,k:(S2-S1)/h})-2*S1/h)
zero((s+k).subs({s:(S1+S2)/h,k:(S2-S1)/h})-2*S2/h)
zero(T.subs(N,N0)-(s+k)/2-z-half)
zero(L.subs({z:c*c/h,k:p/h})*h-(1-r)**2-w*w-(c*c+7*h-A))
for speeds,mi,expected in [({U:1,X:1},mu,2*N+4+2*k),
                            ({H:1,Y:1},mh,2*N+4-2*k),
                            ({F:1,W:1,Y:2,y:-2},mfw,4*N-6)]:
    eq = derivative(speeds,-mi).subs(t,0)
    # For FW the extra terms are 2p-4S2-4c^2.
    if mi == mfw:
        zero(eq-(-6*h+2*p-4*S2-4*c*c+(mi-2)*d))
        eq = -6*h+2*p-4*h*(s+k)/2-4*h*z+(mi-2)*d
    zero((eq.subs({p:h*k,d:h*N})/h-(N*mi-expected)).subs(N,N0))
print("Shears, X, Y, H, (2), (3) and three averaged length identities passed")

# Both signs of (4). The first nonnegative remainder is a sum of two squares.
# The second averages the nonnegative single-winding squares checked above.
wd = sp.Symbol("wd")  # partial_w d
stationary = (sp.diff(f,w)-wd)/2
zero(stationary-(w-x*u+y*v-wd/2))
M = N-R(3,2)+s/2
for sign in (-1,1):
    squares = ((x-sign*u)**2+(y+sign*v)**2)/2
    remainder = (h*(4*N-6)/2-sign*wd)/2
    zero(h*M.subs(s,(S1+S2)/h)-sign*w-squares-remainder+sign*stationary)
zero((h*h*(T*T+M*M)-L*r*r*h-(h*M-w)*(h*M+w)-(1-r*r)*w*w)
     .subs({N:2*Rr/h-k+5,z:((1-r)**2+w*w)/h-7+k}))
print("Both signed shear bounds, M = N - 3/2 + s/2, and the r^2/h bound (4) passed")

# First and second moments. The normalized d_i includes the weight of 1/Q.
Y0 = (4+k)/5
X0 = 2*N/5+Y0
Aj,Ej = (3*au+av)/20,(9*au+av)/400
rho1 = euler(length2,I)
rho2 = euler(rho1,I)
zero(winding(I)-11*Aj)
zero(curvature.subs(rho,length2)*rho1**2+slope.subs(rho,length2)*rho2
     -143*Aj**2+22*Ej)
muN,mhN = 2*N+4+2*k,2*N+4-2*k
EN = (4*N+8)/80+k/25
zero((3*muN+mhN)/20-X0)
zero((9*muN+mhN)/400-EN)
qrate = weight(1/Q,I)
zero(X0+qrate*N-Y0)
variance = sp.Symbol("variance")
d2 = N*(143*((X0/(11*N))**2+variance)-2*EN/N)+2*qrate*X0+qrate**2*N
lower = Y0**2/N+2*X0**2/(11*N)-2*EN
zero(d2-lower-143*N*variance)
print("Winding curvature, mean and exact variance remainder in (6) passed")

# Build the normalized potential jet from the checked block weights.
a,i,j = sp.symbols("a i j")
weights = list(zip(block(ray,R(11,3)),block(I,0),block(J,0)))
def factor(index):
    return sp.exp(sum(t1*t2 for t1,t2 in zip((a,i,j),weights[index])))
# d_i/h already includes its i dependence from Q and the windings.
djet = sp.exp(weights[6][0]*a+weights[6][2]*j)*(N+Y0*i+m2*i**2/2)
f3 = factor(0)*(((1-r*factor(1))**2+w*w)/h + k*factor(2)
       +(s-k)*factor(3)/2+(s+k)*factor(4)/2+z*factor(5)-djet)
exp = sp.exp
printed = exp(6*a+4*i/5+j)*(((1-r*exp(j))**2+w*w)/h+k*exp(g*i+j)
       +exp(a+j)*((s-k)*exp(m*i)+(s+k)*exp(-m*i))/2
       +z*exp(2*a+2*j)-exp(a)*(N+Y0*i+m2*i*i/2))
zero(sp.expand(f3-printed))
def at(expr):
    return (sp.expand(expr.subs({a:0,i:0,j:0}))
            .subs(w**2,L*h-(1-r)**2).expand()
            .subs(r**2,r-T*h).subs(N,N0))
zero(at(f3-1))
for var in a,i,j:
    zero(at(sp.diff(f3,var)))
haa,hai,hii = 2*z-42,-g*k-R(28,5),g*g*k+m*m*s-m2-R(16,25)
haj,hij,hjj = N+2*z-12,(k-4)/5,2*(r*r/h+z-1)
for first,second,target in [(a,a,haa),(a,i,hai),(i,i,hii),
                            (a,j,haj),(i,j,hij),(j,j,hjj)]:
    zero(at(sp.diff(f3,first,second)-target))
print("Weight reconstruction of (5), value, three first and six second derivatives passed")

def tangent(val, slope):
    line = 2*slope*val-slope**2*N
    zero(val**2/N-line-(val-slope*N)**2/N)
    return line

tx = tangent(X0,R(9,20))
ty = tangent(Y0,R(1,20))
B = (2*z-42-2*(g*k+R(28,5))+g*g*k+m*m*s+2*EN
     -R(2,11)*(9*X0/10-81*N/400)-(Y0/10-N/400)-R(16,25))
C = N+2*z-12+(k-4)/5
diag = haa+2*hai+hii
zero(B-diag.subs(m2,ty+R(2,11)*tx-2*EN))
zero(B-diag.subs(m2,d2)-143*N*variance
     -R(2,11)*(X0-R(9,20)*N)**2/N-(Y0-N/20)**2/N)
zero(C-haj-hij)
poly = C*C*L-2*B*(T*T+M*M+(z-1)*L)
det = diag*hjj-C*C
# PSD gives det, diag, hjj >= 0. L>0, B>=diag, and (4) gives gap>=0.
gap = T*T+M*M-L*r*r/h
zero(-poly-(L*det+L*(B-diag)*hjj+2*B*gap))
print("Tangent squares, B and C, and signed determinant remainder (7) passed")

# Check the simplex bijection, homogenize (7) and compare with cubic.py.
a,b1,c1,e = coords = sp.symbols("a b c e")
unit = sum(coords)
inverse = {a:2*(z-21)/63,b1:k/63,c1:(s-k)/63,e:(111-N)/63}
zero((unit.subs(inverse)-1).subs(N,N0))
forward = {z:21+R(63,2)*a,k:63*b1,s:63*(b1+c1),N:111-63*e}
for variable in coords:
    zero(inverse[variable].xreplace(forward)-variable)
zero((N-N0).xreplace(forward)-63*(1-unit))
homogeneous = sp.Poly(poly.xreplace(forward),*coords)
if homogeneous.total_degree() != 3:
    raise ArithmeticError("unexpected degree")
Pstar = sum(val*unit**(3-sum(idx))*prod(v**n for v,n in zip(coords,idx))
            for idx,val in homogeneous.terms())
# SymPy expansion versus the entire rational expression used in the checker.
# The same callable accepts Fraction or SymPy rational division.
zero(Pstar-cubic.cubic(coords))
if sp.Poly(Pstar,*coords).homogeneous_order() != 3:
    raise ArithmeticError("not homogeneous of degree three")
mins = []
seen = set()
def visit(path, expr):
    if path in cubic.splits:
        word = cubic.splits[path]
        if len(word)!=2 or word[0]==word[1] or not set(word)<=set("abce"):
            raise ArithmeticError(word)
        seen.add(path)
        for pair in (word,word[::-1]):
            left,right = (coords["abce".index(letter)] for letter in pair)
            visit((path+" "+pair).strip(),expr.subs(left,left+right))
        return
    expanded = sp.Poly(expr,*coords)
    values = []
    for triple in combinations_with_replacement(range(4),3):
        index = tuple(triple.count(n) for n in range(4))
        value = expanded.coeff_monomial(index)*prod(map(factorial,index))
        if value <= 0:
            raise ArithmeticError((path,index,value))
        values.append(value)
    mins.append(min(values))
visit("",Pstar)
if seen!=set(cubic.splits) or len(mins)!=10:
    raise ArithmeticError("cover mismatch")
zero(min(mins)-R(7292114421,55000))
zero(1-R(48,111)-R(21,37))
print("Simplex, cubic.py identity, ten covering cones and 200 positive coefficients passed")
print("Smallest third difference",min(mins))
