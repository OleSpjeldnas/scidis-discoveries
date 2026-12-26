"""Local theorem near the Bolza surface S (paper.md, proof, section 5), in ball arithmetic.

For every hyperbolic X_Phi given by the harmonic-map (Wolf) parametrisation with 0<||Phi||<=DELTA there is a
trial function showing lambda_1(X_Phi)<=lambda*; and ||Phi||=DELTA forces a period-matrix displacement >RU.
Vertex orientation: theta=0 is a vertex of O.  int_X = 2 int_O.  ig(p*conj(p)*w1)=4 int_O |p|^2/sigma.
"""
import json,os,sys
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from octagon import *
from flint import fmpq,fmpq_series
from verify_bolza_spectrum import eigenfunction
LAM=arb('3.83888726'); DLAM=arb('1e-8')            # |lambda*-LAM|<=DLAM   (verify_bolza_spectrum.py)
GAP=arb('6.28')                                    # second eigenvalue of the same symmetry class
KAPPA=arb('0.15'); DELTA=arb('0.043'); RU=arb('0.022')
NT=6
def fl(p): return P({(a,b):(c if (abs(a-b)//8)%2==0 else -c) for (a,b),c in p.items()})     # rotate by pi/8
def ig(p,mass=False):                              # integral over O of p dxdy (or p dA), vertex orientation
    r=arb(0)
    for (a,b),c in p.items():
        if (a-b)%8==0:
            k=abs(a-b); v=JM(a+b,k) if mass else J(a+b,k); r+=c*v if (k//8)%2==0 else -c*v
    return r
def mid(M): return arb_mat([[arb(M[i,j].mid()) for j in range(M.ncols())] for i in range(M.nrows())])
def up(x): return arb(x.abs_upper())
def hyp(a,b,c):
    co=[fmpq(1)]
    for n in range(NT): co.append(co[-1]*(a+n)*(b+n)/((c+n)*(n+1)))
    return fmpq_series(co,prec=NT+1)
def gauss(a,b,c): g=lambda q:arb(q).gamma(); return g(c)*g(c-a-b)/g(c-a)/g(c-b)
q=fmpq
def differentials():
    """Taylor polynomials of Phi_m = x^{m/2} dx^2/(x(x^4-1)) in the disc coordinate, degree m+8*NT."""
    F0=hyp(q(1,4),q(1,8),q(7,8)); F1=hyp(q(3,8),q(1,4),q(9,8))
    C=rhob(arb.pi()/8)*gauss(q(1,4),q(1,8),q(7,8))/gauss(q(3,8),q(1,4),q(9,8))
    t=(fmpq_series([0,1],prec=NT+1)*(F1/F0)**8).reversion()
    def phi(m):
        s=(F0**(4+m)/F1**m)(t); return P({(m+8*k,0):-4*arb(s[k])/C**(2+m+8*k) for k in range(NT+1)})
    return phi(0),phi(2),phi(4)
def main():
    ok=True
    def rep(name,cond):
        nonlocal ok; ok&=bool(cond); print(('PASS ' if cond else 'FAIL ')+name)
    f,lt=eigenfunction(); f=fl(f); nf=ig(f*f,True)
    # --- distance from the unit approximate eigenfunction to the unit eigenfunction
    r=lap(f)+f*lt; er=up((ig(r*r,True)/nf).sqrt())+up(lt-LAM)*0
    ep=er/(GAP-LAM-2*DLAM); e0=up(2*ep); e1=up(ep*ep*2+(4*ep*ep+er*ep).sqrt())
    rep('||f-fhat||, ||grad(f-fhat)|| < 1e-7',e0<arb('1e-7') and e1<arb('1e-7'))
    # --- sup q^2 <= S0 ||Phi||^2 from the embedded disc of radius arccosh(1+sqrt2)
    S0=up(3/(4*arb.pi()*(1-(2-r2)**3))); rs=S0.sqrt()
    p0,p2,p4=differentials()
    R=arb('0.9'); rv=rhob(arb.pi()/8); B9=rs*4/(1-R*R)**2           # |Phi|<=B9 ||Phi|| on |z|<=R
    et=up(B9*(rv/R)**(8*NT+8)/(1-(rv/R)**8))                       # Taylor tail on O, relative to ||Phi||
    q0,q2,q4=[ig(p*p.conj()*w1) for p in (p0,p2,p4)]              # =2||.||^2_X up to the tail
    # Phi_0-Phi_4: tails et and (rv/R)^4 et, ||Phi_0-Phi_4||=sqrt2 ||Phi_0||; so et also bounds its relative tail
    rep('relative Taylor tail of Phi_0-Phi_4 is at most that of Phi_0',(1+(rv/R)**4)/r2<=1)
    en=up(arb.pi().sqrt()/2*et); rep('norm denominator 1-sqrt(pi)/2*et is positive',1-en>0)   # | ||Phi||-||P|| |<=en ||Phi||
    eq=up((et/4+rs*en)/(1-en))                                    # |q_j/||Phi_j|| - qhat_j/||P_j||| pointwise
    rep('Taylor tail of the differentials < 1e-6',eq<arb('1e-6'))
    d24=p0-p4; q24=q0+q4-2*ig(p0*p4.conj()*w1)
    cor=json.load(open(os.path.join(HERE,'correctors.json')))
    C2=E=V1=V0=arb(0); QQ=P({(0,0):0}); fz=f.dzb(); g2=grad2(f,f)
    for ph,nn,mode,mult in ((p2,q2,4,1),(d24,q24,2,2)):
        qq=ph*ph.conj()*w1*w1*arb(q(1,16)); QQ=QQ+qq*(mult/nn)
        C2+=2*mult*(2*ig(qq*g2)+LAM*ig(qq*f*f,True))/nf/nn
        c=cor[str(mode)]
        for dv in range(mode,60):
            bas=[(m,a) for m in range(mode,dv+1,8 if mode==4 else 4) for a in range((dv-m)//2+1)]
            if len(bas)==len(c): break
        v=P({(0,0):0})
        for (m,a),x in zip(bas,c): v=v+rez(m,a)*arb(x)
        if mode==2: v=v*f                                          # vanishes on the boundary of O
        d=v.dzb(); D=4*ig(v.dz()*d); M=ig(v*v,True)
        V1+=2*mult*D/nf/nn; V0+=2*mult*M/nf/nn
        E+=2*mult*(D-LAM*M-4*ig(ph*fz*w1*d))/nf/nn                 # D0(v)-lam M0(v)-16 Re int Phi f_zb v_zb/sigma
    # errors: Phi tail, f-fhat, lambda*
    s1=LAM.sqrt()+1; dq=2*rs*eq+eq*eq
    eC2=3*(dq*3*(LAM+1)+S0*(2*e1*(2*s1+e1)+LAM*e0*(2+e0))+DLAM*S0)
    eE=3*(4*eq*s1*V1.sqrt()+4*rs*e1*V1.sqrt())+DLAM*V0
    C2=up(C2+eC2); G=arb((-(E+eE)).lower()); V1=up(V1); V0=up(V0)
    # --- K_f=(2-Lap)^{-1}f^2 with Neumann data on O
    ff=f*f; dk=24; kb=[(8*k,j) for k in range(dk//8+1) for j in range((dk-8*k)//2+1)]
    B=[rez(m,j) for m,j in kb]; n=len(B); A=arb_mat(n,n); b=arb_mat(n,1); Bz=[v.dzb() for v in B]; Bc=[v.dz() for v in B]
    for i in range(n):
        b[i,0]=ig(ff*B[i],True)
        for j in range(i,n): A[i,j]=A[j,i]=ig((Bc[i]*Bz[j]+Bz[i]*Bc[j])*2)+2*ig(B[i]*B[j],True)
    x=mid(mid(A).solve(mid(b))); k=P({(0,0):0})
    for i in range(n): k=k+B[i]*x[i,0]
    res=k*2-lap(k)-ff; resL1=(arb.pi()*4).sqrt()*up(2*ig(res*res,True)).sqrt()
    kz,kzb=k.dz().items(),k.dzb().items(); cr=(r2-1).sqrt(); a0=arb.pi()/8
    def dn2(t,_):                                                  # (d_n k)^2 along a side, analytic in t
        e=(acb(0,1)*(t+a0)).exp(); w=acb(0,1)*a0; z=cc*w.exp()-cr*e; zb=cc*(-w).exp()-cr/e
        pz,pb=[acb(1)],[acb(1)]
        for _ in range(dk+1): pz.append(pz[-1]*z); pb.append(pb[-1]*zb)
        s=sum((c*pz[i]*pb[j] for (i,j),c in kz),acb(0))*e+sum((c*pz[i]*pb[j] for (i,j),c in kzb),acb(0))/e
        return s*s
    bd=16*cr*acb.integral(dn2,0,a0,rel_tol=arb(2)**-40,abs_tol=arb(2)**-60).real
    bdL1=2*(up(bd)*8*cr*arb.pi()/4).sqrt()
    KK=2*ig(QQ*k,True)/nf
    Ph=3*(rs+eq)**2/2                                             # sup (2-Lap)^{-1} sum qhat_j^2
    eK=Ph*(resL1+bdL1)/(2*nf)+Ph*e0*(2+e0)+3*dq/2
    rep('Neumann potential error < 1e-3',eK<arb('1e-3'))
    L=up(C2-2*(LAM-DLAM)*(KK-eK))
    # --- first order form on E_0: |N_1(Phi)(f_x,f_y)| for unit Phi=ix, unit f_x,f_y
    dk=18; kb=[(m,j) for m in range(2,dk+1,4) for j in range((dk-m)//2+1)]
    B=[rez(m,j) for m,j in kb]; n=len(B); K=arb_mat(n,n); M=arb_mat(n,n)
    for i in range(n):
        for j in range(i,n):
            K[i,j]=K[j,i]=ig(grad2(B[i],B[j])); M[i,j]=M[j,i]=ig(B[i]*B[j],True)
    Km,Mm=mid(K),mid(M); x=arb_mat([[arb(1)] for _ in range(n)])
    for _ in range(8): x=mid((Km-Mm*(LAM-arb('0.001'))).solve(Mm*x)); x=mid(x*(1/x[0,0]))
    Dx=(x.transpose()*K*x)[0,0]; Mx=(x.transpose()*M*x)[0,0]; ex=up(Dx/Mx-LAM)+DLAM
    px=P({(0,0):0}); Y=P({(0,0):0})
    for i,(m,j) in enumerate(kb):
        px=px+B[i]*x[i,0]; s=1 if (m//2)%4==1 else -1
        Y=Y+P({(m+j,j):arb(1)/2,(j,m+j):-arb(1)/2})*(x[i,0]*s)
    c0=4*ig(p2*px.dzb()*Y.dzb()*w1)/(2*Mx*(q2/2).sqrt())
    ee=(ex*GAP/(GAP-LAM-DLAM)).sqrt(); e1x=ee+ex*s1                 # ||grad(f_x-fhat_x)||
    ec=2*rs*(2*s1*e1x+e1x*e1x)+2*eq*(LAM+1)
    c0=arb((abs(c0)-ec).lower()); c=c0/arb(3).sqrt()
    for nm,v,lo,hi in (('L',L,'1.785','1.795'),('G',G,'2.41','2.42'),('C2',C2,'2.70','2.72'),('V1',V1,'4.46','4.48'),('V0',V0,'0.53','0.54'),('c0',c0,'1.995','2.001')):
        rep(f'constant {nm} in [{lo},{hi}]',arb(lo)<v<arb(hi))
    # --- the two trace/eigenvalue inequalities; every remainder divided by t^2 (resp. t) increases with t
    lam=LAM+DLAM
    def AB(t,k,S):
        Q=S*t*t; H=Q.exp()-1; E2=Q*Q+Q*Q*Q.exp()/2; F0=3; F1=3*lam; v0=V0*t*t; v1=V1*t*t; r=S.sqrt()*t; kk=k*(2+k)
        a=(L-G*(1-k*k))*t*t
        a+=C2*t*t*Q/(1-Q)+4*Q*kk*(1+2*Q)*(F1*v1).sqrt()/(1-Q)**2+2*Q*v1/(1-Q)                  # T1
        a+=2*r*k*v1                                                                            # T2
        a+=2*F1*r*Q*(k+2*kk)+2*r*F1*(E2+H*H/(1-H))+2*r*(2*(F1*v1).sqrt()+v1)*H/(1-H)            # T3
        a+=lam*F0*E2+2*lam*(F0*v0).sqrt()*(2*Q*kk+E2)+lam*v0*H                                 # T4
        a+=lam*(arb(F0).sqrt()+v0.sqrt())**2*H*H                                               # T5
        b=-c*k*t+C2*t*t/(1-Q)+2*r*lam*H/(1-H)+lam*E2+lam*H*H
        return a/t/t,b/t
    a,b=AB(DELTA,KAPPA,S0)
    rep('regime A: trace of N negative for t<=DELTA, t_+<=KAPPA t',a<0)
    rep('regime B: lowest eigenvalue of N negative for t<=DELTA, t_+>=KAPPA t',b<0)
    a,b=AB(arb('0.2'),KAPPA,S0); rep('negative control: the estimate fails at t=0.2',a>0 and b>0)
    # --- period matrices: ||dOmega||_B >= 2 sqrt(kB) t - 2 sqrt2 (k^2/(1-k)+k^3), k=sqrt(S0) t
    g=lambda u:arb(u).gamma(); U=arb.pi()/2
    for u in (q(1,8),q(1,2),q(3,8)): U=U*g(u)/g(1-u)
    # x -> 1/conj(x) swaps hemispheres and 1 <-> x^2, so ||Phi_0||^2_X=||Phi_4||^2_X=(q0+q4)/4, ||Phi_2||^2_X=q2/2
    rep('||Phi_0||^2 = 2||Phi_2||^2 = ||Phi_4||^2 up to 1e-6',abs((q0+q4)/(4*q2)-1)<arb('1e-6'))
    kB=arb(min(q2.lower(),((q0+q4)/4).lower()))*(1+en)**(-2)/U**2; k=rs*DELTA
    rep('period displacement at t=DELTA exceeds RU',2*kB.sqrt()*DELTA-2*r2*(k*k/(1-k)+k**3)>RU)
    print('PROVED' if ok else 'FAILED'); 
    if '-v' in sys.argv: print({n:v.str(8) for n,v in dict(L=L,G=G,C2=C2,V1=V1,V0=V0,c0=c0,eK=eK,eC2=eC2,eE=eE,e1x=e1x,eq=eq,A=AB(DELTA,KAPPA,S0)[0],B=AB(DELTA,KAPPA,S0)[1],s0=2*kB.sqrt(),disp=2*kB.sqrt()*DELTA-2*r2*(k*k/(1-k)+k**3)).items()})
    return ok
if __name__=='__main__': sys.exit(0 if main() else 1)
