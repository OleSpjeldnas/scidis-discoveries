// Neighbourhood of the square.  theorem.md, sec. 7.
#pragma once
#include "cell.h"
// Taylor models in delta=(da1,db1,da2,db2), |delta|_inf=t<=TT:
// f(delta) = sum_{|m|<=DG} c_m delta^m + e, |e|<=r t^(DG+1), every c_m enclosed by an interval.
static const int DG=6,NM=210;static int ME[NM][4],MD[NM],MI[DG+1][DG+1][DG+1][DG+1];static D TT,TP[2*DG+2];
static void tminit(D T){TT=T;TP[0]=1;for(int k=1;k<2*DG+2;k++)TP[k]=up(TP[k-1]*T);int n=0;for(int d=0;d<=DG;d++)for(int a=d;a>=0;a--)for(int b=d-a;b>=0;b--)for(int c=d-a-b;c>=0;c--){int e=d-a-b-c;ME[n][0]=a;ME[n][1]=b;ME[n][2]=c;ME[n][3]=e;MD[n]=d;MI[a][b][c][e]=n++;}}
struct TM{I c[NM];D r;TM():r(0){}TM(I a):r(0){c[0]=a;}
  // sup |f| / t^k, where k is at most the lowest degree present
  D mg(int k)const{D s=up(r*TP[DG+1-k]);for(int m=0;m<NM;m++)if(MD[m]>=k)s=up(s+up(mag(c[m])*TP[MD[m]-k]));return s;}};
static TM var(int k){TM f;f.c[1+k]=I(1);return f;}
static TM operator+(const TM&a,const TM&b){TM f;for(int m=0;m<NM;m++)f.c[m]=a.c[m]+b.c[m];f.r=up(a.r+b.r);return f;}
static TM operator*(I k,const TM&a){TM f;for(int m=0;m<NM;m++)f.c[m]=k*a.c[m];f.r=up(mag(k)*a.r);return f;}
static TM operator-(const TM&a,const TM&b){return a+I(-1)*b;}
static bool zero(I a){return a.lo==0&&a.hi==0;}
static TM operator*(const TM&a,const TM&b){TM f;D r=up(up(a.r*b.mg(0))+up(b.r*a.mg(0)));
  for(int i=0;i<NM;i++)if(!zero(a.c[i]))for(int j=0;j<NM;j++)if(!zero(b.c[j])){int d=MD[i]+MD[j];I p=a.c[i]*b.c[j];
    if(d>DG)r=up(r+up(mag(p)*TP[d-DG-1]));else{int m=MI[ME[i][0]+ME[j][0]][ME[i][1]+ME[j][1]][ME[i][2]+ME[j][2]][ME[i][3]+ME[j][3]];f.c[m]=f.c[m]+p;}}
  f.r=r;return f;}
// f^s for s=-1 or 1/2: Taylor to order DG about c_0, Lagrange remainder on the range
static TM pw(const TM&f,bool root){TM h=f,o,pk(I(1));h.c[0]=I(0);I x=f.c[0];D H=h.mg(1),R=up(H*TT);I X(dn(x.lo-R),up(x.hi+R));if(!(X.lo>0)){fprintf(stderr,"pw\n");exit(2);}
  I b(1),y=root?isqrt(x):inv(x),Y=root?isqrt(X):inv(X);D s=root?.5:-1;
  for(int k=0;k<=DG+1;k++){if(k)b=b*I(s-(k-1))/I(k);if(k<=DG){o=o+(b*y)*pk;y=y/x;Y=Y/X;pk=pk*h;}else{D e=mag(b*Y);for(int j=0;j<=DG;j++)e=up(e*H);o.r=up(o.r+e);}}return o;}
// a function on the reference triangle: nodal values of a polynomial plus uniform distance rho to it
struct Fn{Fld f;D rho;};
struct Form{const Space&s;std::vector<const Fn*> F;std::vector<TM> c;Form(const Space&s_):s(s_){}
  void add(const TM&k,const Fn&f){F.push_back(&f);c.push_back(k);}
  // |sum|^2: first collect the field in front of every delta^m, so that cancellation between the
  // summands is kept; the tails r t^(DG+1) of the coefficients enter through the triangle inequality
  TM sq()const{TM o;std::vector<Fld> g;std::vector<int> id;D tail=0,sum=0;const int A=F.size();
    for(int a=0;a<A;a++)if(c[a].r>0)tail=up(tail+up(c[a].r*up(isqrt(s.ip(F[a]->f,F[a]->f)).hi+F[a]->rho)));
    for(int m=0;m<NM;m++){Fld f;f.v.assign(s.Q,0);D e=0,S=0;int n=0;for(int a=0;a<A;a++){I k=c[a].c[m];if(zero(k))continue;n++;D h=mid(k);const D*x=F[a]->f.v.data();for(int q=0;q<s.Q;q++)f.v[q]+=h*x[q];
        e=up(e+up(up(mag(k)*up(F[a]->f.e+F[a]->rho))+up(rad(k)*F[a]->f.m)));S=up(S+up(std::fabs(h)*F[a]->f.m));}
      if(!n)continue;f.e=up(e+up(S*up((n+2)*1.2e-16)))+1e-290;f.m=0;for(D z:f.v)f.m=std::max(f.m,std::fabs(z));sum=up(sum+up(isqrt(s.ip(f,f)).hi*TP[MD[m]]));g.push_back(std::move(f));id.push_back(m);}
    D r=up(up(2*up(tail*sum))+up(up(tail*tail)*TP[DG+1]));
    for(size_t x=0;x<g.size();x++)for(size_t y=x;y<g.size();y++){I p=s.ip(g[x],g[y])*I(x==y?1:2);int i=id[x],j=id[y],d=MD[i]+MD[j];
      if(d>DG)r=up(r+up(mag(p)*TP[d-DG-1]));else{int m=MI[ME[i][0]+ME[j][0]][ME[i][1]+ME[j][1]][ME[i][2]+ME[j][2]][ME[i][3]+ME[j][3]];o.c[m]=o.c[m]+p;}}
    o.r=r;return o;}
  // floating-point nodal values of the coefficient of delta^m (used only to choose trial functions)
  V coef(int m)const{V r(s.Q,0.);for(size_t a=0;a<F.size();a++){D k=mid(c[a].c[m]);if(k!=0)for(int q=0;q<s.Q;q++)r[q]+=k*F[a]->f.v[q];}return r;}};
// Lower bound of G/t^2 over |omega|_inf=1, 0<=t<=T by bisection (coordinate 4 is t); G has no terms of degree <2.
struct Pos{const TM&G;long n;D best;
  I ev(const I*w,I t,int dk)const{I s(0),pt[DG-1],P[4][DG+1];pt[0]=I(1);for(int k=1;k<DG-1;k++)pt[k]=I(std::max(0.0,dn(pt[k-1].lo*t.lo)),up(pt[k-1].hi*t.hi));
    for(int k=0;k<4;k++){P[k][0]=I(1);P[k][1]=w[k];for(int e=2;e<=DG;e++)P[k][e]=e%2?w[k]*P[k][e-1]:sqr(P[k][e/2]);}
    for(int m=5;m<NM;m++){I p=G.c[m]*pt[MD[m]-2];if(dk>=0){if(!ME[m][dk])continue;p=p*I(ME[m][dk]);}
      for(int k=0;k<4;k++){int e=ME[m][k]-(k==dk);if(e)p=p*P[k][e];}s=s+p;}return s;}
  bool go(D*lo,D*hi,int face,int dep){n++;if(dep>60||n>20000000)return false;I w[4],c[4],t(lo[4],hi[4]);for(int k=0;k<4;k++){w[k]=I(lo[k],hi[k]);c[k]=I(.5*(lo[k]+hi[k]));}
    I v=ev(c,t,-1);D b=dn(v.lo-up(G.r*TP[DG-1]));D g[4];for(int k=0;k<4;k++){g[k]=0;if(k==face)continue;g[k]=up(mag(ev(w,t,k))*rad(w[k]));b=dn(b-g[k]);}
    if(b>0){best=std::min(best,b);return true;}int j=face?0:1;for(int k=0;k<4;k++)if(k!=face&&g[k]>g[j])j=k;if(v.hi-v.lo>2*g[j])j=4;D m=.5*(lo[j]+hi[j]),s=hi[j];hi[j]=m;bool ok=go(lo,hi,face,dep+1);hi[j]=s;if(!ok)return false;s=lo[j];lo[j]=m;ok=go(lo,hi,face,dep+1);lo[j]=s;return ok;}};
// true iff lambda_1>q off the square on the box |z-(1/2,1/2,0,1)|<=D0
static bool squarecell(D D0,FILE*log){Box B{{.5-D0,.5-D0,-D0,1-D0},{.5+D0,.5+D0,D0,1+D0}};D T=0;
  {I z[4],p[4];for(int k=0;k<4;k++)z[k]=I(B.lo[k],B.hi[k]);pmap(z,p);for(int k=0;k<4;k++)T=std::max(T,mag(p[k]-I(.5)));}tminit(T);
  Geo g(B);auto hx=hullidx(g);D lambdaTwo=lam2(g,hx);I ka=I(1)-I(g.qhi)/I(lambdaTwo);if(!(ka.lo>0))return false;
  const int N=10,n=26;Space s(N,n);int Q=s.Q;
  // exact eigenfunction u0=(c1-c2)/2, c1=cos(pi y), c2=cos(pi(2x+y)), as Taylor polynomials (degree<=24, distance<=2e-13)
  Fn u0,S1,S2,A0;{VX x,w;gauss(n,x,w);const X pi(3.141592653589793,1.2246467991473532e-16,1e-32);Fn*o[4]={&u0,&S1,&S2,&A0};for(Fn*f:o){f->f.v.assign(Q,0);f->f.e=f->f.m=0;f->rho=2e-13;}
    auto tr=[&](X a,X&c,X&sn){X b=pi*a,b2=b*b,t(1);c=X(1);for(int k=1;k<=12;k++){t=X(-1)*t*b2*inv(X((2*k-1)*(2*k)));c=c+t;}t=b;sn=b;for(int k=1;k<=11;k++){t=X(-1)*t*b2*inv(X((2*k)*(2*k+1)));sn=sn+t;}};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){int q=i*n+j;X y=x[j],xi=x[i]*(X(1)-y),c,sn;tr(y-X(.5),c,sn);X c1=X(-1)*sn,s1=c;tr(X(2)*xi+y-X(1),c,sn);X c2=X(-1)*c,s2=X(-1)*sn;
      X v[4]={X(.5)*(c1-c2),s1,s2,X(.5)*(xi*c1-(s2-s1)*inv(X(2)*pi))};for(int k=0;k<4;k++){Fld&f=o[k]->f;f.v[q]=v[k].h;f.e=std::max(f.e,fup(std::fabs(v[k].l)+v[k].e)*1.01);f.m=std::max(f.m,std::fabs(v[k].h));}}}
  // parameters and theta_i=q beta_i as Taylor models
  TM a[2],b[2],al[2],be[2],ib[2],th[2];for(int i=0;i<2;i++){a[i]=var(2*i);b[i]=var(2*i+1);al[i]=TM(I(.5))+a[i];be[i]=TM(I(.5))+b[i];ib[i]=pw(be[i],false);}
  TM h;{TM l2[4],dt[4],l[4],cr[4],o=TM(I(1)),k=TM(I(-1)*PI),pp[4]={al[0],be[0],al[1],be[1]},S=be[0]+be[1];lendot(pp,l2,dt);for(int j=0;j<4;j++)l[j]=pw(l2[j],true);
    cr[0]=al[0]*be[1]+al[1]*be[0];cr[1]=be[1];cr[2]=(o-al[0])*be[1]+(o-al[1])*be[0];cr[3]=be[0];
    for(int j=0;j<4;j++)k=k+(l[(j+3)&3]*l[j]+dt[j])*pw(cr[j],false);TM P=l[0]+l[1]+l[2]+l[3];h=(P+pw(P*P-I(2)*(S*k),true))*pw(S,false);}
  TM qq=CC*(h*h);const I th0=I(2)*sqr(PI);
  for(int i=0;i<2;i++){th[i]=qq*be[i];if(!(th[i].c[0].lo<=th0.hi&&th0.lo<=th[i].c[0].hi))return false;th[i].c[0]=th0;} // q=4 pi^2 at the square
  // first-order correction u_k (floating point)
  static Fn ux[4][2],uy[4][2],uA[4][2],uu[4][2];{int m=s.Nu;V K(m*m,0.),z(m,0.);for(int i=0;i<2;i++){for(int k=0;k<s.nu;k++){D r=0;for(int q=0;q<Q;q++)r+=s.w[q]*u0.f.v[q]*s.U.t[k*Q+q];z[s.gu(i,k)]+=r;for(int l=0;l<s.nu;l++){int x=k*s.nu+l;K[s.gu(i,k)*m+s.gu(i,l)]+=s.Kxx[x]-s.Kxy[x]-s.Kxy[l*s.nu+k]+2*s.Kyy[x]-mid(th0)*s.Mu[x];}}}
    for(int k=0;k<m;k++)for(int l=0;l<m;l++)K[k*m+l]+=1e3*z[k]*z[l];Chol ch(K,m);if(!ch.ok)return false;
    for(int d=0;d<4;d++){V r(m,0.);for(int i=0;i<2;i++){D da=d==2*i,db=d==2*i+1,t1=mid(th[i].c[1+d]);for(int k=0;k<s.nu;k++){D y=0;for(int q=0;q<Q;q++){D x0=M_PI*S2.f.v[q],t0=-.5*M_PI*S1.f.v[q],vx=s.Ux.t[k*Q+q],vt=s.Uy.t[k*Q+q]-.5*vx;y+=s.w[q]*(db*(x0*vx-4*t0*vt)-2*da*(x0*vt+t0*vx)-t1*u0.f.v[q]*s.U.t[k*Q+q]);}r[s.gu(i,k)]-=y;}}
      ch.solve(&r[0]);for(int i=0;i<2;i++){V c(s.nu);for(int k=0;k<s.nu;k++)c[k]=r[s.gu(i,k)];uu[d][i]={s.field(s.U,&c[0]),0};ux[d][i]={s.field(s.Ux,&c[0]),0};uy[d][i]={s.field(s.Uy,&c[0]),0};uA[d][i]={s.field(s.A,&c[0]),0};}}}
  // F = a(u), u=u0+sum delta_k u_k
  TM F;for(int i=0;i<2;i++){Form f1(s),f2(s),f3(s);f1.add(TM(PI),S2);f2.add(TM(I(-.5)*PI),S1);f2.add(I(-1)*PI*a[i],S2);f3.add(TM(I(1)),u0);
    for(int k=0;k<4;k++){TM v=var(k);f1.add(v,ux[k][i]);f2.add(v,uy[k][i]);f2.add(I(-1)*(v*al[i]),ux[k][i]);f3.add(v,uu[k][i]);}F=F+be[i]*f1.sq()+ib[i]*f2.sq()-th[i]*f3.sq();}
  D m1=0;for(int m=0;m<5;m++){if(!(F.c[m].lo<=0&&F.c[m].hi>=0))return false;m1=std::max(m1,mag(F.c[m]));F.c[m]=I(0);} // exactly zero, sec. 7
  // residuals; the stream functions psi_m, 1<=|m|<=4, are least-squares fits
  std::vector<Form> R1(2,Form(s)),R2(2,Form(s));for(int i=0;i<2;i++){TM t=th[i];t.c[0]=I(0);R1[i].add(PI*b[i],S2);R1[i].add(PI*a[i],S1);R1[i].add(t,A0);R2[i].add(I(-1)*PI*a[i],S2);R2[i].add(PI*b[i],S1);
    for(int k=0;k<4;k++){TM v=var(k);R1[i].add(v*be[i],ux[k][i]);R1[i].add(v*th[i],uA[k][i]);R2[i].add(v,uy[k][i]);R2[i].add(I(-1)*(v*al[i]),ux[k][i]);}}
  static Fn px[NM][2],py[NM][2];{int m=s.Np;V K(m*m,0.);for(int i=0;i<2;i++)for(int k=0;k<s.np;k++)for(int l=0;l<s.np;l++){int x=k*s.np+l;K[s.gp(i,k)*m+s.gp(i,l)]+=2*s.Syy[x]-s.Sxy[x]-s.Sxy[l*s.np+k]+s.Sxx[x];}Chol ch(K,m);if(!ch.ok)return false;
    for(int j=1;j<70;j++){V r(m,0.);for(int i=0;i<2;i++){V t1=R1[i].coef(j),t2=R2[i].coef(j);D sg=i?-1:1;for(int k=0;k<s.np;k++){D z=0;for(int q=0;q<Q;q++)z+=s.w[q]*(s.Py.t[k*Q+q]*2*t1[q]-s.Px.t[k*Q+q]*(t1[q]+t2[q]));r[s.gp(i,k)]+=sg*z;}}
      ch.solve(&r[0]);TM mo;mo.c[j]=I(1);for(int i=0;i<2;i++){V c(s.np);for(int k=0;k<s.np;k++)c[k]=(i?-1:1)*r[s.gp(i,k)];px[j][i]={s.field(s.Px,&c[0]),0};py[j][i]={s.field(s.Py,&c[0]),0};
        R1[i].add(I(-1)*mo,py[j][i]);R1[i].add(mo*al[i],px[j][i]);R2[i].add(mo*be[i],px[j][i]);}}}
  TM E;for(int i=0;i<2;i++)E=E+ib[i]*(R1[i].sq()+R2[i].sq());
  TM G=I(ka.lo)*F-E;Pos ps{G,0,1e300};bool ok=true;for(int f=0;f<4&&ok;f++)for(int e=-1;e<=1&&ok;e+=2){D lo[5]={-1,-1,-1,-1,0},hi[5]={1,1,1,1,T};lo[f]=hi[f]=e;ok=ps.go(lo,hi,f,0);}
  if(log)fprintf(log,"square: T=%.5f kappa>=%.4f |c0,c1|<=%.1e rF=%.3g rE=%.3g boxes=%ld min=%.4g %s\n",T,ka.lo,m1,F.r,E.r,ps.n,ps.best,ok?"ok":"FAIL");
  if(log&&getenv("DBG")){fprintf(log,"E lin ");for(int m=0;m<15;m++)fprintf(log," %.2e",mid(E.c[m]));fprintf(log,"\nF    ");for(int m=0;m<15;m++)fprintf(log," %.3g",mid(F.c[m]));fprintf(log,"\n");}
  return ok;}
