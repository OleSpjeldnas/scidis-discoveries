def require(ok, *msg):
    if not ok:
        raise SystemExit(f"check failed: {msg}")


import random
from fractions import Fraction as F
def consts(c0):
    eta=F(1,10**5); l1=min(eta,c0)/16; ze=l1/10; ta=ze/1000; vt=c0*ta/100; th=vt/4; nu=th/10; rho=(nu/20)**2; la=rho/1200; be=la/100
    w=200*la; mu=nu/10
    ck={}
    def c(n,v): ck[n]=bool(v)
    c('rho=6w',rho==6*w); c('mu',4*rho==mu**2)
    c('Jsize',4*(2*eta)<9*eta); c('E',1041*eta<F(11,1000))
    c('880',440*eta*(2+be)<1000*eta)
    c('step1',11*eta>4*be)
    c('Zr',1-eta-F(4,5)-F(11,1000)>F(1,10))
    c('L6 x1',eta-be>l1); c('L6 no x1',c0/2-be>l1); c('L6 mix',7*la>be and 200*la>=200*be)
    c('L-prime',w>3*be)
    c('3.3',ze+2*rho<=F(3,2)*ze and F(3,2)*ze/(l1/2)<=F(3,10) and l1/2+be<l1 and F(7,10)*(2-2*ze-rho)>1 and 200*l1<1)
    c('L7',3*rho<=mu and be<mu)
    c('W=X size',2*ze-nu>200*be); c('i a',th-nu>be); c('i b',ze/25-nu>be); c('i -',ze-2*nu>be)
    c('iii',2*th<c0/2); c('iv deg',2*th+be<=3*th<=c0*ze); c('iv size',F(3,4)*ze>F(5,2)*th+nu)
    c('vi1',ze/2>=3*th and be<=th and ze-3*nu>3*th and 1-4*nu>be)
    c('t1',nu+2*th<=vt and 3*th<=vt)
    h=ze/2
    c('1a',ta>=vt and h-3*vt>vt and ze/2-vt>=vt)
    c('FX',F(1,5)*h-2*vt>2*ta and ta/5>be)
    c('FY',h-2*ta>=ze/4 and 2*h-2*vt-ta>2*ta and 5*ta-F(3,2)*vt>=4*ta and ta*ze/8>be)
    c('1bad',10*ta+2*vt<=11*ta)
    c('Z',2*ta-5*vt>4*be and ta-5*vt>4*be and h-5*vt>vt)
    c('mid',vt<ta and 2*h-2*ta>=ze/4 and h-2*ta>vt and 1-2*th-4*ta>vt)
    c('both bad',11*ta<h); c('h0',h-2*vt>ta and h-vt>ta and vt+ta<2*ta and (2*h-vt)/2>2*ta)
    return ck
for c0 in (F(1),F(1,100),F(1,10**9)):
    failed=[n for n,v in consts(c0).items() if not v]; print(c0,failed); require(not failed, failed)
# tree counting
random.seed(1); t51=tA=t01=0; tight=0
for it in range(150000):
    n=random.randint(3,16); r=random.random()
    adj=[[] for _ in range(n)]; arc=set()
    for v in range(1,n):
        p=random.randrange(max(0,v-3),v) if r<.4 else random.randrange(v)
        adj[p].append(v);adj[v].append(p); arc.add((p,v) if random.random()<.5 else (v,p))
    lf={v for v in range(n) if len(adj[v])==1}; K=[v for v in range(n) if v not in lf]; m=len(K);k=len(lf)
    a={v:sum((v,u) in arc for u in adj[v] if u in lf) for v in K}; b={v:sum((u,v) in arc for u in adj[v] if u in lf) for v in K}
    for x in K:
        l=k-a[x]; c=sum((x,u) in arc for u in adj[x] if u not in lf)
        A={x};st=[x]
        while st:
            v=st.pop()
            for u in adj[v]:
                if (u,v) in arc and u not in A:A.add(u);st.append(u)
        s=sum(1 for v in A if v!=x and not any((u,v) in arc for u in adj[v]))
        require(c<=l)
        if len(A)>1: require(len(A)+s<=m+2*(l-c)-c, (arc,x)); tA+=1; tight+=len(A)+s==m+2*(l-c)-c
        # all y with directed K-path to x
        for y in A:
            if y in lf: continue
            cp=c; cm=sum((u,y) in arc for u in adj[y] if u not in lf)
            require(k-a[x]-b[y]>=cp+cm); t51+=1
print(tA,tight,t51)
