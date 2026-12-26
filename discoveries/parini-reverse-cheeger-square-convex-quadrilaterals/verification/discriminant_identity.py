import sympy as sp
t1,t2,t3,l0,l1,l2,l3=sp.symbols('t1 t2 t3 l0 l1 l2 l3')
s=lambda t:2*t/(1+t*t); c=lambda t:(1-t*t)/(1+t*t)
C,S=sp.Integer(1),sp.Integer(0);e=[(C,S)]
for t in(t1,t2,t3): C,S=sp.factor(C*c(t)-S*s(t)),sp.factor(S*c(t)+C*s(t));e.append((C,S))
# closure solved by Cramer
r=[-(l0*e[0][k]+l1*e[1][k]) for k in(0,1)];d=e[2][0]*e[3][1]-e[2][1]*e[3][0]
L=[l0,l1,sp.cancel((r[0]*e[3][1]-r[1]*e[3][0])/d),sp.cancel((e[2][0]*r[1]-e[2][1]*r[0])/d)]
A=sum(L[i]*L[j]*(e[i][0]*e[j][1]-e[i][1]*e[j][0]) for i in range(3) for j in range(i+1,3))/2
t0=-(t1+t2+t3-t1*t2*t3)/(1-t1*t2-t2*t3-t1*t3)
P=sum(L);D=L[0]+L[2]-L[1]-L[3]
print('residual:',sp.cancel(sp.together(P**2-4*(t0+t1+t2+t3)*A-t0*t1*t2*t3*D**2)))
