// Parameter boxes z=(x,f,dx,dy), the map z->p, and the elementary cells.  theorem.md, secs. 2-5.
#pragma once
#include "jet.h"
#include <vector>
struct Box{D lo[4],hi[4];};
struct Pt{I a1,b1,a2,b2;};                      // p = (alpha1,beta1,alpha2,beta2)
template<class T>static inline void pmap(const T*z,T*p){T g=T(I(1))-z[1];p[0]=z[0]+g*z[2];p[1]=g*z[3];p[2]=z[0]-z[1]*z[2];p[3]=z[1]*z[3];}
static inline I perI(const I*p){I o(1);return hypo(p[0],p[1])+hypo(o-p[0],p[1])+hypo(p[2],p[3])+hypo(o-p[2],p[3]);}
// jets of p and h4 in the variables z over the box z
static bool h4z(const I*z,J2*p,J2&h,J2*l=0,J2*ct=0){J2 Z[4],cr[4],l_[4],c_[4],o=J2(I(1));for(int k=0;k<4;k++){Z[k]=J2(z[k]);Z[k].g[k]=I(1);}pmap(Z,p);
  cr[0]=Z[0]*Z[3];cr[1]=p[3];cr[2]=(o-Z[0])*Z[3];cr[3]=p[1];return h4(p,cr,Z[3],h,l?l:l_,ct?ct:c_);}
// upper bound of f on the box from jets at the centre (c) and over the box (b), radii r
static D upper(const J2&c,const J2&b,const D*r){I t1=I(c.v.hi),t2=t1;for(int k=0;k<4;k++){t1=t1+I(mag(b.g[k]))*I(r[k]);t2=t2+I(mag(c.g[k]))*I(r[k])+I(.5)*I(std::max(0.0,b.h[HI[k][k]].hi))*sqr(I(r[k]));
    for(int l=k+1;l<4;l++)t2=t2+I(mag(b.h[HI[k][l]]))*I(r[k])*I(r[l]);}return std::min(b.v.hi,std::min(t1.hi,t2.hi));}
struct Geo{Box B;I P[16][4];I X[34],Y[34];D qhi,Shi,Slo;bool col;  // vertex images, hull points, q upper bound, collapse
  Geo(const Box&b):B(b),col(false){for(int v=0;v<16;v++){I z[4];for(int k=0;k<4;k++)z[k]=I(v>>k&1?b.hi[k]:b.lo[k]);pmap(z,P[v]);X[2+v]=P[v][0];Y[2+v]=P[v][1];X[18+v]=P[v][2];Y[18+v]=-P[v][3];}
    X[0]=Y[0]=Y[1]=I(0);X[1]=I(1);Slo=b.lo[3];Shi=b.hi[3];D m=0;for(int v=0;v<16;v++){I S(v>>3&1?b.hi[3]:b.lo[3]);m=std::max(m,(perI(P[v])/S).hi);}
    // plain enclosures; cot(t/2)>=0 and kappa>=4 always
    I z[4],p[4],l2[4],dt[4],l[4],cr[4],o(1);D cl[4],k4=0;for(int k=0;k<4;k++)z[k]=I(b.lo[k],b.hi[k]);pmap(z,p);lendot(p,l2,dt);for(int j=0;j<4;j++)l[j]=isqrt(l2[j]);
    cr[0]=z[0]*z[3];cr[1]=p[3];cr[2]=(o-z[0])*z[3];cr[3]=p[1];
    for(int j=0;j<4;j++){I n=l[(j+3)&3]*l[j];cl[j]=0;D c=std::max(0.0,cr[j].lo),d=(n-dt[j]).hi;if(cr[j].hi>0)cl[j]=std::max(cl[j],(I(std::max(0.0,(n+dt[j]).lo))/I(cr[j].hi)).lo);if(d>0)cl[j]=std::max(cl[j],(I(c)/I(d)).lo);k4=dn(k4+cl[j]);}
    I M=I(2)*I(m),dd=sqr(M)-I(8)*(I(std::max(4.0,k4))-PI)/I(Shi);D hh=(I(.5)*(M+isqrt(I(dd.hi)))).hi; // increasing in P/A and A, decreasing in kappa
    J2 pc[4],pb[4],hc,hb,lc[4],lb[4],cc[4],cb[4];I zc[4];D r[4];for(int k=0;k<4;k++){D c=mid(z[k]);zc[k]=I(c);r[k]=rad(z[k]);}
    bool ok=h4z(zc,pc,hc,lc,cc)&&h4z(z,pb,hb,lb,cb);if(ok)hh=std::min(hh,upper(hc,hb,r));
    qhi=(CC*sqr(I(hh))).hi;
    // side j collapses before 1/h4:  l_j h4 <= cot(t_j/2)+cot(t_{j+1}/2)   (>= 2 tan(e/4), e the exterior angle sum)
    for(int j=0;j<4&&!col;j++){int j1=(j+1)&3;D L=(l[j]*I(hh)).hi;if(L<=dn(cl[j]+cl[j1])){col=true;break;}
      if(ok&&upper(lc[j]*hc-cc[j]-cc[j1],lb[j]*hb-cb[j]-cb[j1],r)<=0){col=true;break;}
      I vx[4]={I(0),p[2],o,p[0]},vy[4]={I(0),-p[3],I(0),p[1]};int q=(j+3)&3,n=(j+2)&3;I ax=vx[j]-vx[q],ay=vy[j]-vy[q],bx=vx[n]-vx[j1],by=vy[n]-vy[j1];
      I den=l[q]*l[j1];if(!(den.lo>0))continue;I cs=(ax*bx+ay*by)/den,sn=ax*by-ay*bx;if(!(sn.lo>0&&cs.hi<1&&cs.hi>-1))continue;
      I t2=(I(1)-I(cs.hi))/(I(1)+I(cs.hi));if(L<=(I(2)*isqrt(t2)/(I(1)+isqrt(I(1)+t2))).lo)col=true;}}};
static bool domcell(const Box&b){return up(b.hi[0]+b.hi[1])<1;}
static bool thincell(const Box&b){D m=(b.lo[2]<=0&&b.hi[2]>=0)?0:std::min(std::fabs(b.lo[2]),std::fabs(b.hi[2]));
  I lambdaTwo=sqr(I(m))+sqr(I(b.lo[3]));return b.hi[3]<=(I(.04)*I(std::max(1.0,lambdaTwo.lo))).lo;}
// lower bound for lambda_2 over the box
static D lam2(const Geo&G,const std::vector<int>&h){I best=I(4)*PI*sqr(J01)/I(G.Shi);D b=best.lo;int n=h.size();
  for(int k=0;k<n;k++){D c=mid(G.X[h[(k+1)%n]])-mid(G.X[h[k]]),s=mid(G.Y[h[(k+1)%n]])-mid(G.Y[h[k]]);I N=sqr(I(c))+sqr(I(s));if(!(N.lo>1e-20))continue;
    D a0=1e300,a1=-1e300,e0=1e300,e1=-1e300;for(int j=0;j<34;j++){I t=I(c)*G.X[j]+I(s)*G.Y[j],e=I(c)*G.Y[j]-I(s)*G.X[j];a0=std::min(a0,t.lo);a1=std::max(a1,t.hi);e0=std::min(e0,e.lo);e1=std::max(e1,e.hi);}
    D u=up(a1-a0),v=up(e1-e0);if(u<v)std::swap(u,v);b=std::max(b,(N*sqr(PI)*(I(4)/sqr(I(u))+I(1)/sqr(I(v)))).lo);}
  return b;}
static std::vector<int> hullidx(const Geo&G){std::vector<int> o(34);for(int i=0;i<34;i++)o[i]=i;V x(34),y(34);for(int i=0;i<34;i++){x[i]=mid(G.X[i]);y[i]=mid(G.Y[i]);}
  std::sort(o.begin(),o.end(),[&](int a,int b){return x[a]<x[b]||(x[a]==x[b]&&(y[a]<y[b]||(y[a]==y[b]&&a<b)));});
  auto cr=[&](int a,int b,int c){return (x[b]-x[a])*(y[c]-y[a])-(y[b]-y[a])*(x[c]-x[a]);};std::vector<int> h;
  for(int pass=0;pass<2;pass++){size_t k0=h.size();for(int i:o){while(h.size()>=k0+2&&cr(h[h.size()-2],h.back(),i)<=1e-14)h.pop_back();h.push_back(i);}h.pop_back();std::reverse(o.begin(),o.end());}
  return h;}
// one Riccati step for w''=(V-q)w, y=w'/w >= y0 at the left end; returns lower bound at the right end, or fails
static bool ric(D&y,D Vlo,D qh,I d){D v=Vlo-qh;
  if(v>=0){D k=dn(std::sqrt(std::max(0.0,dn(dn(v)))));if(!(k>1e-6))k=0;if(k==0){I w=I(1)+I(y)*d;if(!(w.lo>0))return false;y=(I(y)/w).lo;return true;}
    I x=I(k)*d;int m=0;while(x.hi>.5){x=x*I(.5);m++;}I x2=sqr(x);
    I a=I(1)+x2/(I(3)+x2/I(5)),b=I(1)+x2/(I(3)+x2/(I(5)+x2/(I(7)+x2/(I(9)+x2/I(11)))));I bb=I(1)+x2/(I(3)+x2/(I(5)+x2/(I(7)+x2/I(9))));(void)a;
    I t=hull(x/b,x/bb);for(;m>0;m--)t=I(2)*t/(I(1)+sqr(t));t.hi=std::min(t.hi,1.0);
    I dn_=I(k)+I(y)*t;if(!(dn_.lo>0))return false;y=(I(k)*(I(y)+I(k)*t)/dn_).lo;return true;}
  D k=up(std::sqrt(up(up(-v))));I x=I(k)*d;if(!(x.hi<20))return false;int m=1;while(x.hi/m>.5)m++;x=x/I(m);I x2=sqr(x);
  I s=x*(I(1)-x2/I(6)*(I(1)-x2/I(20)*(I(1)-x2/I(42)*(I(1)-x2/I(72)*(I(1)-x2/I(110)*I(0,1))))));
  I c=I(1)-x2/I(2)*(I(1)-x2/I(12)*(I(1)-x2/I(30)*(I(1)-x2/I(56)*(I(1)-x2/I(90)*I(0,1)))));
  for(;m>0;m--){I w=I(k)*c+I(y)*s;if(!(w.lo>0))return false;y=(I(k)*(I(y)*c-I(k)*s)/w).lo;}return true;}
// Chord profile from the vertices themselves (theorem.md, sec. 5).  Coordinates T=cx+sy, E=cy-sx.  len(T) is concave,
// zero at the extreme vertices e0,e1, with knots at the middle vertices i,j.  le[k] bounds the chord through vertex k by
// the crossings N/|D| with the two opposite edges, D=(T-increment of the edge)/(cross product of the edge about vertex k).
static bool knot(const Geo&G,D c,D s,D q,int NB,bool two=false){const Box&b=G.B;I z[4],T[4],cc(c),ss(s),o(1),N=sqr(cc)+sqr(ss);for(int k=0;k<4;k++)z[k]=I(b.lo[k],b.hi[k]);
  T[0]=I(0);T[2]=cc;for(int v=0;v<16;v++){I u=cc*G.P[v][2]-ss*G.P[v][3],w=cc*G.P[v][0]+ss*G.P[v][1];T[1]=v?hull(T[1],u):u;T[3]=v?hull(T[3],w):w;}
  int e0=0,e1=0;for(int k=1;k<4;k++){if(mid(T[k])<mid(T[e0]))e0=k;if(mid(T[k])>mid(T[e1]))e1=k;}
  int m[2],nm=0;for(int k=0;k<4;k++)if(k!=e0&&k!=e1){if(nm==2)return false;m[nm++]=k;}if(nm!=2)return false;if(mid(T[m[0]])>mid(T[m[1]]))std::swap(m[0],m[1]);
  I x=z[0],y=o-x,f=z[1],g=o-f,r=z[2]/z[3],d=inv(z[3]);
  // E[k][0]: edge k+1 -> k+2, E[k][1]: edge k+2 -> k+3 (indices mod 4)
  I E[4][2]={{cc*(y*d/f+r)+ss,ss+cc*(r-y*d/g)},{ss*g/y+cc*(g*r/y-d),-(ss*g/x+cc*(d+g*r/x))},{-(cc*(x*d/g+r)+ss),cc*(x*d/f-r)-ss},{cc*(d-f*r/x)-ss*f/x,cc*(d+f*r/y)+ss*f/y}};
  I le[4];
  for(int a=0;a<2;a++){int k=m[a],p=(k+3)&3,n=(k+1)&3;if(!(T[k].lo>T[e0].hi&&T[k].hi<T[e1].lo))return false;
    // k on the lower chain if T[p]<T[k]<T[n]; the chord then ends on an edge with negative increment
    int sg=T[p].hi<T[k].lo&&T[k].hi<T[n].lo?-1:T[n].hi<T[k].lo&&T[k].hi<T[p].lo?1:0;if(!sg)return false;
    D L=1e300;for(int u=0;u<2;u++){I w=sg>0?E[k][u]:-E[k][u];if(w.lo>0&&w.hi<1e300)L=std::min(L,(N/w).hi);}if(!(L<1e299))return false;le[k]=I(L);}
  D g0=T[e0].lo,g1=T[e1].hi,W=g1-g0;I dm=T[m[1]]-T[m[0]];bool ord=dm.lo>0;
  auto line=[&](D t){D A=0,C=0;for(int a=0;a<2;a++){int k=m[a];if(!(ord&&a==1))A=std::max(A,(le[k]*(o+(I(t)-T[k])/(T[k]-T[e0]))).hi);if(!(ord&&a==0))C=std::max(C,(le[k]*(o+(T[k]-I(t))/(T[e1]-T[k]))).hi);}
    return std::pair<D,D>(A,C);};
  V h;for(int i=0;i<=NB;i++)h.push_back(g0+W*i/NB);for(int a=0;a<2;a++)h.push_back(mid(T[m[a]]));std::sort(h.begin(),h.end());
  {V v;v.push_back(g0);for(D t:h)if(t-v.back()>1e-6*W&&g1-t>1e-6*W)v.push_back(t);v.push_back(g1);h.swap(v);}
  // two: is lambda_2 >= q?  slopes of the edges k -> k+1 in the (T,E) frame, extremal at the 16 vertex images
  I sl[4];if(two)for(int k=0;k<4;k++){int sg=0;for(int v=0;v<16;v++){const I*P=G.P[v];I X[4]={I(0),P[2],o,P[0]},Y[4]={I(0),-P[3],I(0),P[1]};I X1=X[(k+1)&3]-X[k],Y1=Y[(k+1)&3]-Y[k],dt=cc*X1+ss*Y1;
      int g=dt.lo>0?1:dt.hi<0?-1:0;if(!g||(sg&&g!=sg))return false;sg=g;I w=(cc*Y1-ss*X1)/dt;sl[k]=v?hull(sl[k],w):w;}}
  D yv=1e12;int cut=0;auto a=line(h[0]);for(size_t i=0;i+1<h.size();i++){auto n=line(h[i+1]);D len=std::min(std::max(a.first,n.first),std::max(a.second,n.second));len=std::max(len,1e-9*W);
    if(two){D K=0;for(int u=0;u<4;u++)for(int l=0;l<4;l++){bool uu=mid(T[(u+1)&3])<mid(T[u]),ll=mid(T[(l+1)&3])>mid(T[l]);if(!uu||!ll)continue;
        auto on=[&](int k){I J=hull(T[k],T[(k+1)&3]);return J.lo<=h[i+1]&&J.hi>=h[i];};if(!on(u)||!on(l))continue;
        for(D sa:{sl[l].lo,sl[l].hi})for(D sb:{sl[u].lo,sl[u].hi})K=std::max(K,(sqr(PI)*(sqr(I(sa))+I(sa)*I(sb)+sqr(I(sb)))/I(3)+sqr(I(sb)-I(sa))/I(4)).hi);}
      I g=I(4)*sqr(PI)-I(q)*sqr(I(len));if(!(g.lo>0))return false;D p=(I(g.lo)/(I(K)+I(g.lo))).lo;if(!(p>1e-6))return false;D V=((sqr(PI)/sqr(I(len))-I(q))/I(p)).lo;
      for(;;){D z=(I(yv)/I(p)).lo;if(ric(z,V,0,I(h[i+1])-I(h[i]))){yv=(I(z)*I(p)).lo;break;}if(cut++)return false;yv=1e12;}
      a=n;continue;}
    if(!ric(yv,(sqr(PI)/sqr(I(len))).lo,q,I(h[i+1])-I(h[i])))return false;a=n;}
  return true;}
// best s with lambda_2 >= s over the box from the two-mode slice bound, s in [q,2.2q]; 0 if none
static D lam2s(const Geo&G,const std::vector<int>&h){int n=h.size();V x(n),y(n);for(int i=0;i<n;i++){x[i]=mid(G.X[h[i]]);y[i]=mid(G.Y[h[i]]);}
  D bw=1e300,bc=1,bs=0,asp=1;for(int k=0;k<n;k++){D c=x[(k+1)%n]-x[k],s=y[(k+1)%n]-y[k],l=std::sqrt(c*c+s*s);if(!(l>1e-9))continue;c/=l;s/=l;
    D a0=1e300,a1=-1e300,e0=1e300,e1=-1e300;for(int j=0;j<n;j++){D t=c*x[j]+s*y[j],e=c*y[j]-s*x[j];a0=std::min(a0,t);a1=std::max(a1,t);e0=std::min(e0,e);e1=std::max(e1,e);}
    if(e1-e0<bw){bw=e1-e0;bc=c;bs=s;asp=bw/(a1-a0);}}
  D best=0;for(int kk=0;kk<5;kk++){D tt=asp*(kk-2)*.3,c=bc-bs*tt,s=bs+bc*tt;I NN=sqr(I(c))+sqr(I(s));auto ok=[&](D S){return knot(G,c,s,(I(S)/NN).hi,60,true);};
    D a=std::max(best,G.qhi),b=2.2*G.qhi;if(!ok(a))continue;for(int i=0;i<4;i++){D m=.5*(a+b);(ok(m)?a:b)=m;}best=a;}
  return best;}
static bool slicecell(const Geo&G,const std::vector<int>&h,int NB=60){int n=h.size();V x(n),y(n);for(int i=0;i<n;i++){x[i]=mid(G.X[h[i]]);y[i]=mid(G.Y[h[i]]);}
  D bw=1e300,bc=1,bs=0,asp=1;for(int k=0;k<n;k++){D c=x[(k+1)%n]-x[k],s=y[(k+1)%n]-y[k],l=std::sqrt(c*c+s*s);if(!(l>1e-9))continue;c/=l;s/=l;
    D a0=1e300,a1=-1e300,e0=1e300,e1=-1e300;for(int j=0;j<n;j++){D t=c*x[j]+s*y[j],e=c*y[j]-s*x[j];a0=std::min(a0,t);a1=std::max(a1,t);e0=std::min(e0,e);e1=std::max(e1,e);}
    if(e1-e0<bw){bw=e1-e0;bc=c;bs=s;asp=bw/(a1-a0);}}
  static const int ORD[17]={8,9,7,10,6,11,5,12,4,13,3,14,2,15,1,16,0};
  for(int kk=0;kk<17;kk++){D tt=asp*(ORD[kk]-8)*.15,c=bc-bs*tt,s=bs+bc*tt;I NN=sqr(I(c))+sqr(I(s));D q=(I(G.qhi)/NN).hi;
    I T[34],E[34];D g0=1e300,g1=-1e300,e0=1e300,e1=-1e300;for(int j=0;j<34;j++){T[j]=I(c)*G.X[j]+I(s)*G.Y[j];E[j]=I(c)*G.Y[j]-I(s)*G.X[j];g0=std::min(g0,T[j].lo);g1=std::max(g1,T[j].hi);e0=std::min(e0,E[j].lo);e1=std::max(e1,E[j].hi);}
    if((sqr(PI)/sqr(I(up(e1-e0)))).lo>q)return true;
    if(knot(G,c,s,q,NB))return true;
    D W=g1-g0;V t(n);for(int i=0;i<n;i++)t[i]=mid(T[h[i]]);
    // edges: hull is counter-clockwise, so t increasing along an edge <=> lower chain
    struct Ln{D a,b,m;I c;};std::vector<Ln> Lo,Up;V g;
    for(int i=0;i<=NB;i++)g.push_back(g0+W*i/NB);for(int i=0;i<n;i++)g.push_back(t[i]);std::sort(g.begin(),g.end());
    {V r;r.push_back(g0);for(D z:g)if(z-r.back()>1e-6*W&&g1-z>1e-6*W)r.push_back(z);r.push_back(g1);g.swap(r);}
    for(int i=0;i<n;i++){int j=(i+1)%n;D dt=t[j]-t[i];if(std::fabs(dt)<1e-7*W)continue;D m=(mid(E[h[j]])-mid(E[h[i]]))/dt;Ln L;L.a=std::min(t[i],t[j]);L.b=std::max(t[i],t[j]);L.m=m;
      D b=dt>0?1e300:-1e300;for(int r=0;r<34;r++){I z=E[r]-I(m)*T[r];if(dt>0)b=std::min(b,z.lo);else b=std::max(b,z.hi);}L.c=I(b);(dt>0?Lo:Up).push_back(L);}
    if(Lo.empty()||Up.empty())continue;
    auto pick=[&](std::vector<Ln>&L,D z)->const Ln&{size_t b=0;D bd=1e300;for(size_t i=0;i<L.size();i++){D d=std::max(L[i].a-z,z-L[i].b);if(d<bd){bd=d;b=i;}}return L[b];};
    D yv=1e12;bool ok=true;
    for(size_t i=0;i+1<g.size()&&ok;i++){D z=.5*(g[i]+g[i+1]);const Ln&u=pick(Up,z);const Ln&l=pick(Lo,z);I sl=I(u.m)-I(l.m),ic=u.c-l.c;D len=std::max((sl*I(g[i])+ic).hi,(sl*I(g[i+1])+ic).hi);
      len=std::max(len,1e-9*W);ok=ric(yv,(sqr(PI)/sqr(I(len))).lo,q,I(g[i+1])-I(g[i]));}
    if(ok)return true;}
  return false;}
