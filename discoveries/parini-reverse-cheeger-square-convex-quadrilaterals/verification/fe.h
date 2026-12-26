// Polynomial spaces on the reference triangle a=1-x-y, b=x, c=y and the
// second-order (flux) certificate on a parameter box.  See theorem.md, sec. 6.
#pragma once
#include "dd.h"
#include <vector>
#include <memory>
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef std::vector<D> V;typedef std::vector<I> VI;
// ---- Gauss-Legendre on [0,1]: every node enclosed by a sign change of P_n; n disjoint
// enclosures are all the zeros.  Weight 1/((1-t^2)P_n'(t)^2).
typedef std::vector<X> VX;
static void gauss(int n,VX&x,VX&w){x.resize(n);w.resize(n);
  auto P=[&](X t,X&d){X a(1),b=t;for(int k=1;k<n;k++){X c=(X(2*k+1)*t*b-X(k)*a)*inv(X(k+1));a=b;b=c;}d=X(n)*(t*b-a)*inv(t*t-X(1));return b;};
  std::vector<X> T(n);
  for(int i=0;i<n;i++){X t(-std::cos(3.141592653589793*(i+.75)/(n+.5))),d;for(int k=0;k<8;k++){X p=P(t,d);d.e=0;t=t-p*inv(d);t.e=0;}
    D e=1e-28;auto sg=[](X v){return v.h+v.l-v.e*1.01>0?1:v.h+v.l+v.e*1.01<0?-1:0;};
    for(;;e*=2){if(e>1e-20){fprintf(stderr,"gauss\n");exit(2);}X d1;int s=sg(P(t-X(e),d1)),r=sg(P(t+X(e),d1));if(s*r<0)break;}
    T[i]=X(t.h,t.l,fup(e+U2));P(T[i],d);w[i]=inv((X(1)-T[i]*T[i])*d*d);x[i]=(X(1)+T[i])*X(.5);}
  for(int i=1;i<n;i++)if(!(T[i-1].h+1e-6<T[i].h)){fprintf(stderr,"gauss order\n");exit(2);}
  VX t=w;for(int k=0;k<2*n;k++){X s=-inv(X(k+1));for(int i=0;i<n;i++){s=s+t[i];t[i]=t[i]*x[i];} // consistency: sum w_i x_i^k encloses 1/(k+1)
    if(!(std::fabs(s.h+s.l)<=s.e*1.01)){fprintf(stderr,"gauss moment\n");exit(2);}}}
// value/gradient triple of polynomials in (x,y)
struct T3{X v,x,y;};
static inline T3 operator*(T3 a,T3 b){return{a.v*b.v,a.x*b.v+a.v*b.x,a.y*b.v+a.v*b.y};}
static inline T3 operator+(T3 a,T3 b){return{a.v+b.v,a.x+b.x,a.y+b.y};}
static inline T3 sc(X k,T3 a){return{k*a.v,k*a.x,k*a.y};}
static void leg(T3 t,T3 s2,int n,std::vector<T3>&o){o.clear();o.push_back({X(1),X(0),X(0)});if(n>0)o.push_back(t);
  for(int k=1;k<n;k++)o.push_back(sc(inv(X(k+1)),sc(X(2*k+1),t*o[k])+sc(X(-k),s2*o[k-1])));}
// u-basis: ns shared functions (nonzero on the diagonal y=0), then interior ones.  mode 1: psi-basis
static void basis(int deg,int mode,X x,X y,std::vector<T3>&o){
  T3 b{x,X(1),X(0)},c{y,X(0),X(1)},a{X(1)-x-y,X(-1),X(-1)};std::vector<T3> L,M;o.clear();
  T3 one{X(1),X(0),X(0)};
  auto edge=[&](T3 p,T3 q){leg(q+sc(X(-1),p),(p+q)*(p+q),deg-2,L);T3 pq=p*q;for(int k=0;k<=deg-2;k++)o.push_back(sc(X(2*k+3),pq*L[k]));};
  if(mode)o.push_back(b);
  edge(a,b);
  if(mode){o.push_back(c);edge(b,c);edge(c,a);}
  leg(b+sc(X(-1),a),(a+b)*(a+b),deg-3,L);leg(sc(X(2),c)+sc(X(-1),one),one,deg-3,M);T3 abc=a*b*c;
  for(int i=0;i<=deg-3;i++)for(int j=0;i+j<=deg-3;j++)o.push_back(sc(X((2*i+3)*(2*j+3)),abc*L[i]*M[j]));}
struct Tab{int n,Q;V t;V mx,rd; // t[j*Q+q]; true value within rd[j] of t
  void init(int n_,int Q_){n=n_;Q=Q_;t.assign(n*Q,0);mx.assign(n,0);rd.assign(n,0);}
  void set(int j,int q,X v){D m=v.h;t[j*Q+q]=m;mx[j]=std::max(mx[j],std::fabs(m));rd[j]=std::max(rd[j],fup(std::fabs(v.l)+v.e));}};
struct Fld{V v;D e,m;}; // nodal values, uniform error bound, max |value|
struct Space{int N,n,Q,nu,us,np,ps,Nu,Np;V w;D ws,wr; // us,ps = shared counts; Nu,Np = global dofs; ws>=sum(w[q]+r_q), wr>=sum r_q
  Tab U,Ux,Uy,A,Px,Py;V Kxx,Kxy,Kyy,Mu,Sxx,Sxy,Syy;
  static V gram(const Tab&a,const Tab&b,const V&w){V r(a.n*b.n);for(int i=0;i<a.n;i++)for(int j=0;j<b.n;j++){D s=0;for(int q=0;q<a.Q;q++)s+=w[q]*a.t[i*a.Q+q]*b.t[j*a.Q+q];r[i*b.n+j]=s;}return r;}
  Space(int N_,int n_=0):N(N_){n=n_?n_:N+2;Q=n*n;VX x,g;gauss(n,x,g);w.resize(Q);ws=wr=0;D wl=0;
    std::vector<T3> o;basis(N,0,x[0],x[0],o);nu=o.size();us=N-1;basis(N+2,1,x[0],x[0],o);np=o.size();ps=N+2;
    Nu=us+2*(nu-us);Np=ps+2*(np-ps);U.init(nu,Q);Ux.init(nu,Q);Uy.init(nu,Q);A.init(nu,Q);Px.init(np,Q);Py.init(np,Q);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){int q=i*n+j;X y=x[j],s1=x[i]*(X(1)-y),W=g[i]*g[j]*(X(1)-y);D rq=fup(std::fabs(W.l)+W.e);
      if(!(W.h>0&&W.e>=0&&rq<W.h)){fprintf(stderr,"weight\n");exit(2);}w[q]=W.h;ws=up(ws+up(W.h+rq));wr=up(wr+rq);wl=dn(wl+dn(W.h-rq));
      basis(N,0,s1,y,o);for(int k=0;k<nu;k++){U.set(k,q,o[k].v);Ux.set(k,q,o[k].x);Uy.set(k,q,o[k].y);}
      basis(N+2,1,s1,y,o);for(int k=0;k<np;k++){Px.set(k,q,o[k].x);Py.set(k,q,o[k].y);}
      VX s(nu);for(int m=0;m<n;m++){basis(N,0,s1*x[m],y,o);for(int k=0;k<nu;k++)s[k]=s[k]+g[m]*o[k].v;}
      for(int k=0;k<nu;k++)A.set(k,q,s1*s[k]);}
    if(!(wl<=.5&&.5<=ws)){fprintf(stderr,"weight sum\n");exit(2);}
    Kxx=gram(Ux,Ux,w);Kxy=gram(Ux,Uy,w);Kyy=gram(Uy,Uy,w);Mu=gram(U,U,w);Sxx=gram(Px,Px,w);Sxy=gram(Px,Py,w);Syy=gram(Py,Py,w);}
  int gu(int i,int k)const{return k<us?k:k+i*(nu-us);} int gp(int i,int k)const{return k<ps?k:k+i*(np-ps);}
  Fld field(const Tab&T,const D*c)const{Fld f;f.v.assign(Q,0);D e=0;for(int k=0;k<T.n;k++){D a=c[k];const D*t=&T.t[k*Q];for(int q=0;q<Q;q++)f.v[q]+=a*t[q];e+=std::fabs(a)*(T.rd[k]*1.01+(T.n+3)*1.2e-16*T.mx[k]);}
    f.e=e*1.0001+1e-290;f.m=0;for(D z:f.v)f.m=std::max(f.m,std::fabs(z));return f;}
  // enclosure of the exact integral of the product of the two underlying polynomials
  I ip(const Fld&a,const Fld&b)const{D s=0;for(int q=0;q<Q;q++)s+=w[q]*a.v[q]*b.v[q];
    D E=ws*(a.m*b.e+b.m*a.e+a.e*b.e)+a.m*b.m*(ws*((Q+6)*1.2e-16)+wr);E=E*1.0001+1e-290;return I(dn(s-E),up(s+E));}};
struct LC{D c;const Fld*f;};
static Fld comb(int Q,std::initializer_list<LC> L){Fld r;r.v.assign(Q,0);r.e=0;D s=0;for(auto&l:L)if(l.c!=0){D c=l.c;const D*x=l.f->v.data();for(int q=0;q<Q;q++)r.v[q]+=c*x[q];r.e+=std::fabs(c)*l.f->e;s+=std::fabs(c)*l.f->m;}
  r.e=(r.e+s*(L.size()+2)*1.2e-16)*1.0001+1e-290;r.m=0;for(D z:r.v)r.m=std::max(r.m,std::fabs(z));return r;}
// dense Cholesky (floating point; its output is only a trial function, never trusted)
struct Chol{int n;V L;bool ok;Chol():n(0),ok(false){}
  Chol(V A,int n_):n(n_),L(std::move(A)),ok(true){for(int j=0;j<n;j++){D*Lj=&L[j*n];
      for(int k=0;k<j;k++){D s=0;const D*Lk=&L[k*n];for(int m=0;m<k;m++)s+=Lj[m]*Lk[m];Lj[k]=(Lj[k]-s)*Lk[k];}
      D d=Lj[j];for(int m=0;m<j;m++)d-=Lj[m]*Lj[m];if(!(d>0)){ok=false;return;}Lj[j]=1/std::sqrt(d);}}
  void solve(D*b)const{for(int i=0;i<n;i++){D s=b[i];const D*l=&L[i*n];for(int k=0;k<i;k++)s-=l[k]*b[k];b[i]=s*l[i];}
    for(int i=n-1;i>=0;i--){D s=b[i]*L[i*n+i];b[i]=s;const D*l=&L[i*n];for(int k=0;k<i;k++)b[k]-=s*l[k];}}};
