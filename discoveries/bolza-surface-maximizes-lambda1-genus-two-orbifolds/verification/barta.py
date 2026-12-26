"""Mixed Barta certificates on two pieces of the regular right-angled octagon O (ball arithmetic).

For a piece G with boundary part D (Dirichlet) and part N (Neumann): if w>0 on the closure of G,
-Lap w >= MU w in G and the outward normal derivative of w is >=0 on N, then the lowest mixed
eigenvalue of G is >= MU.   Lap = (1-r^2)^2/4 * (d_xx+d_yy).
 A: 0<=theta<=pi/8, N = side with midpoint at angle 0 and the ray theta=pi/8
 C: 0<=theta<=pi/2, N = side with midpoint at angle pi/4 and the ray theta=0
"""
from flint import arb, ctx
MU=arb("3.9")
CERT={'A':[(0,0,2113),(0,1,-6157),(0,2,-57253),(0,3,-86331),(1,0,-15678),(1,1,95947),(1,2,89884),(2,0,38694),(2,1,-87652),(3,0,-27310)],
'C':[(0,0,91),(0,1,-128),(0,2,-4066),(0,3,32904),(0,4,-46431),(1,0,17732),(1,1,-4118),(1,2,20738),(1,3,-94128),(2,0,-19435),(2,1,21961),(2,2,94128),(3,0,-21681),(3,1,-29273),(4,0,-4384)]}
def hull(c,h): return arb(c,h)
def diff(p,v):
    q={}
    for (a,b),k in p.items():
        if v==0 and a: q[a-1,b]=q.get((a-1,b),0)+k*a
        if v==1 and b: q[a,b-1]=q.get((a,b-1),0)+k*b
    return q
def add(p,q,s=1):
    r=dict(p)
    for k,v in q.items(): r[k]=r.get(k,0)+v*s
    return r
def mul(p,q):
    r={}
    for (a,b),u in p.items():
        for (c,d),v in q.items(): r[a+c,b+d]=r.get((a+c,b+d),0)+u*v
    return r
def ev(p,px,py):
    s=arb(0)
    for (a,b),k in p.items():
        if k: s+=k*px[a]*py[b]
    return s
def pw(x,n=12):
    l=[arb(1)]
    for _ in range(n): l.append(l[-1]*x)
    return l
def check(name,mu=MU):
    ctx.prec=64
    w={(a,b):arb(k)/4096 for a,b,k in CERT[name]}
    wx,wy=diff(w,0),diff(w,1); L=add(diff(wx,0),diff(wy,1))
    om={(0,0):arb(1),(2,0):arb(-1),(0,2):arb(-1)}
    q=add(mul(mul(om,om),L),{k:v*mu*4 for k,v in w.items()})       # 4(Lap w + mu w), must be <=0
    fs=[(w,1),(q,-1)]; gr=[(f,s,diff(f,0),diff(f,1)) for f,s in fs]
    c2=arb(2).sqrt(); c=c2.sqrt(); r2=c2-1; pi=arb.pi()
    lo,hi,sides,nside,(ray,sg)={'A':(arb(0),pi/8,[0],arb(0),(pi/8,1)),'C':(arb(0),pi/2,[0,1,2],pi/4,(arb(0),-1))}[name]
    tan=None if name=='C' else (pi/8).tan()
    C=[(c*(pi/4*s).cos(),c*(pi/4*s).sin()) for s in sides]
    n=0; h0=arb(1)/32; st=[(arb(2*i+1)/32,arb(2*j+1)/32,h0) for i in range(11) for j in range(11)]   # covers [0,.6875]^2
    while st:
        x,y,h=st.pop(); X=hull(x,h);Y=hull(y,h)
        if any((X-a)*(X-a)+(Y-b)*(Y-b)<r2 for a,b in C): continue      # beyond a side circle
        if tan is not None and Y-h*2>tan*(X+h*2): continue
        n+=1; px,py,pcx,pcy=pw(X),pw(Y),pw(x),pw(y); ok=True
        for f,s,fx,fy in gr:
            v=(ev(f,pcx,pcy)+hull(0,h)*ev(fx,px,py)+hull(0,h)*ev(fy,px,py))*s
            if not v>0: ok=False;break
        if not ok:
            if h<arb(2)**-12: return False,n
            for a in(-1,1):
                for b in(-1,1): st.append((x+h/2*a,y+h/2*b,h/2))
    # Neumann side: points c e^{is}-r e^{i(s+phi)}, outward normal e^{i(s+phi)}
    r=r2.sqrt()
    def side(ph):                                     # |phi|<=pi/7 contains the side (half-angle pi/8)
        nx,ny=(nside+ph).cos(),(nside+ph).sin(); X=c*nside.cos()-r*nx; Y=c*nside.sin()-r*ny
        if ph.abs_lower()>pi/8 or (name=='A' and ph>0): return None   # A keeps the half with y>=0, i.e. phi<=0
        px,py=pw(X),pw(Y); return nx*ev(wx,px,py)+ny*ev(wy,px,py)
    def onray(R):
        px,py=pw(R*ray.cos()),pw(R*ray.sin()); return sg*(-ray.sin()*ev(wx,px,py)+ray.cos()*ev(wy,px,py))
    m=0
    for g,c0,h0 in ((side,arb(0),pi/7),(onray,arb("0.325"),arb("0.325"))):
        st=[(c0,h0)]
        while st:
            x,h=st.pop(); v=g(hull(x,h))
            if v is None: continue
            m+=1
            if not v>0:
                if h<arb(2)**-16: return False,(n,m)
                st+=[(x-h/2,h/2),(x+h/2,h/2)]
    return True,(n,m)
if __name__=='__main__':
    print(check('A'),check('C'),'control mu=8.6/5.6',check('A',arb('8.6')),check('C',arb('5.6')))
