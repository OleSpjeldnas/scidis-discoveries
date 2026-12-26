// Rigorous lower bound phi(Omega) > P on (Siegel reduced domain, x3>=0, y2<=YMAX) minus the ball N(Omega-Omega_B)<=RU.
// Interval arithmetic: IEEE double, round-to-nearest, each result widened outward (dn, up exceed one ulp).
// +,-,*,/ and sqrt are correctly rounded. libm log/atan2 values are only approximations that logI/argI verify;
// libm exp/floor are used only in terms(), whose list verify_tail.py checks. Type U: upper bounds of nonnegative numbers.
// Box centres and radii are dyadic with radius >=1e-9, so centre +- radius is exact.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <thread>
#include <mutex>
#include <atomic>
using namespace std;
typedef double D; typedef long long ll;
static inline D dn(D x){return x-fabs(x)*2.3e-16-1e-300;} static inline D up(D x){return x+fabs(x)*2.3e-16+1e-300;}
struct I{D a,b;I(D x=0):a(x),b(x){} I(D x,D y):a(x),b(y){}};
static inline I operator+(I x,I y){return I(dn(x.a+y.a),up(x.b+y.b));}
static inline I operator-(I x,I y){return I(dn(x.a-y.b),up(x.b-y.a));}
static inline I operator-(I x){return I(-x.b,-x.a);}
static inline I operator*(I x,I y){D p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static inline I inv(I x){if(x.a<=0&&x.b>=0){fprintf(stderr,"div0\n");exit(3);}return I(dn(1/x.b),up(1/x.a));}
static inline I operator/(I x,I y){return x*inv(y);}
static inline I hull(I x,I y){return I(min(x.a,y.a),max(x.b,y.b));}
static inline D mag(I x){return max(fabs(x.a),fabs(x.b));}
struct U{D v;U(D x=0):v(x){}};
static inline U operator+(U x,U y){return U(up(x.v+y.v));}
static inline U operator*(U x,U y){return U(up(x.v*y.v));}
static inline U over(U x,D lo){return U(up(x.v/lo));} // lo>0: a lower bound of the divisor
static inline U magU(I x){return U(mag(x));}
static inline U hypU(U x,U y){return U(up(sqrt((x*x+y*y).v)));}
static I RF[210],RC[30],RS[30];static void tab(){for(int n=1;n<210;n++)RF[n]=I(1)/I((D)n);for(int n=1;n<30;n++){RC[n]=I(1)/I((D)(2*n-1)*(2*n));RS[n]=I(1)/I((D)(2*n)*(2*n+1));}}
static I expI(I x){ // via scaling and Taylor
  auto f=[](D t){int k=0;D y=t;while(fabs(y)>.25){y/=2;k++;}I s(1),p(1);for(int n=1;n<=14;n++){p=p*I(y)*RF[n];s=s+p;}D e=1e-20;s=s+I(-e,e);while(k--)s=s*s;return s;}; // .25^15/15!*2<1.5e-21
  return I(f(x.a).a,f(x.b).b);}
static void cs(I t,I&c,I&s){ // |t|<=3.3; Taylor, terms to t^45: 3.3^45/45!<2e-33
  I t2=t*t,p(1);c=I(1);for(int n=1;n<=22;n++){p=-(p*t2*RC[n]);c=c+p;}
  p=t;s=t;for(int n=1;n<=22;n++){p=-(p*t2*RS[n]);s=s+p;}
  D e=1e-25;c=c+I(-e,e);s=s+I(-e,e);}
static U expU(D t){return U(expI(I(t)).b);}
static I logI(I x){auto f=[](D t){D y=log(t);I r=I(t)*expI(I(-y));return I(y)+I(dn(1-up(1/r.a)),up(r.b-1));};return I(f(x.a).a,f(x.b).b);}
struct C{I r,i;};
static inline C operator*(C x,C y){return C{x.r*y.r-x.i*y.i,x.r*y.i+x.i*y.r};}
static inline C cinv(C x){I n=inv(x.r*x.r+x.i*x.i);return C{x.r*n,-(x.i*n)};}
static I argI(C w){D y=atan2(.5*(w.i.a+w.i.b),.5*(w.r.a+w.r.b));I c,s;cs(I(-y),c,s);C u=w*C{c,s};if(u.r.a<=0){fprintf(stderr,"arg\n");exit(3);}I q=u.i/u.r;return I(y)+hull(q,I(0));}
static const I PI(3.141592653589793,3.1415926535897936);
static const I Z3(1.2020569031595942,1.2020569031595945);
static const D TAU=1e-6; // bound of the omitted Fourier terms (tail proof)
static D P,RU,YMAX;
struct T{D v[3];D m,c;}; static vector<T> TT; // v=(l,k,b), m, ctilde(m); TT[0]=(0,0,1)
static vector<ll> ct(int M){int N=M+8;vector<ll>p(N,0),t(N,0),c(M+2);p[0]=1;for(int n=1;4*n<N;n++)for(int j=0;j<6;j++)for(int i=4*n;i<N;i++)p[i]+=p[i-4*n];
  for(int k=0;4*k*k<N;k++)t[4*k*k]-=k?2:1;for(int k=0;(2*k+1)*(2*k+1)<N;k++)t[(2*k+1)*(2*k+1)]+=2;
  for(int m=-1;m<=M;m++){ll s=0;for(int j=0;j<=m+1;j++)s+=t[j]*p[m+1-j];c[m+1]=s;}return c;}
static void terms(){auto c=ct(120);TT.push_back(T{{0,0,1},-1,(D)c[0]});
  for(int k=0;k<=12;k++)for(int l=0;l<=12;l++){if(!k&&!l)continue;int B=(int)floor(sqrt(4.*k*l+1)+1e-9);for(int b=-B;b<=B;b++){int m=4*k*l-b*b;if(m>120||m<-1||!c[m+1])continue;
    D q=exp(-sqrt(3.)*M_PI*(l+k-abs(b)/2.)),a=-log(q),B2=fabs((D)c[m+1])*(20/(9*M_PI*M_PI)*q*(1+a)/(1-q)+abs(m)*q/(1-q));if(B2>=1e-8)TT.push_back(T{{(D)l,(D)k,(D)b},(D)m,(D)c[m+1]});}}}
struct Box{D c[6],r[6];};
static thread_local D LB=0;
// metric N^2 = tr(Yi dO Yi conj dO) = tr(Yi dX Yi dX)+tr(Yi dY Yi dY), Yi at Bolza: Y=(s2/3)[[2,1],[1,2]], Yi=(1/s2)[[2,-1],[-1,2]]
static I nq(const I*d){ // d=(d11,d22,d12)
  I w(2),a=w*d[0]-d[2],b=w*d[2]-d[1],c=w*d[2]-d[0],e=w*d[1]-d[2];return (a*a+w*b*c+e*e)*I(.5);}
static D norm2max(const Box&B){ // convex quadratic form: maximum at a corner
  static const D q2=sqrt(2.);static const I s(dn(q2),up(q2)),th=I(1)/I(3);static const I b0[6]={-th,-th,th,I(2)*s*th,I(2)*s*th,s*th};U t;
  for(int h=0;h<2;h++){D best=0;for(int j=0;j<8;j++){I d[3];for(int i=0;i<3;i++)d[i]=I(B.c[3*h+i]+((j>>i&1)?1:-1)*B.r[3*h+i])-b0[3*h+i];best=max(best,nq(d).b);}t=t+U(best);}return t.v;}
// true only if the box certainly misses the reduced domain
static bool excl(const Box&B){const D*x=B.c,*y=B.c+3,*rx=B.r,*ry=B.r+3;
  if(x[2]+rx[2]<0||y[2]+ry[2]<0)return true;
  for(int i=0;i<3;i++)if(fabs(x[i])-rx[i]>.5)return true;
  if(y[1]+ry[1]<y[0]-ry[0])return true; if(2*(y[2]-ry[2])>y[0]+ry[0])return true;
  for(int i=0;i<2;i++){U a=U(fabs(x[i]))+rx[i],b=U(y[i])+ry[i];if((a*a+b*b).v<1)return true;}
  I X=I(x[0])+I(x[1])-I(2*x[2]),YY=I(y[0]+ry[0])+I(y[1]+ry[1])-I(2)*I(y[2]-ry[2]);U rX=U(rx[0])+rx[1]+2*rx[2],yy=magU(YY);
  for(int d=-2;d<=2;d++){U a=magU(X+I(d))+rX;if((a*a+yy*yy).v<1)return true;}
  U ra=hypU(rx[0],ry[0]),rb=hypU(rx[1],ry[1]),rv=hypU(rx[2],ry[2]);
  for(int a=-1;a<2;a++)for(int b=-1;b<2;b++)for(int c=-1;c<2;c++){C z{I(x[0]+a),I(y[0])},w{I(x[1]+b),I(y[1])},v{I(x[2]+c),I(y[2])},p=z*w,q=v*v;
    U A=hypU(magU(z.r),y[0]),Bb=hypU(magU(w.r),y[1]),V=hypU(magU(v.r),y[2]),dt=hypU(magU(p.r-q.r),magU(p.i-q.i));
    if((dt+A*rb+Bb*ra+ra*rb+U(2)*V*rv+rv*rv).v<1)return true;}
  return false;}
// returns true if phi>P proven on box (as far as it meets the reduced domain); else sc = split scores
static bool test(const Box&B,D*sc){const D*r=B.r;const U P2(6.2831853071796); // >2pi
  I x[3],y[3];for(int i=0;i<3;i++){x[i]=I(B.c[i]);y[i]=I(B.c[3+i]);}
  D detmin=(I(B.c[3]-r[3])*I(B.c[4]-r[4])-I(B.c[5]+r[5])*I(B.c[5]+r[5])).a;if(detmin<.2){for(int i=0;i<6;i++)sc[i]=i<3?0:r[i];return false;}
  D vm=hypU(fabs(B.c[2])+r[2],fabs(B.c[5])+r[5]).v;bool sing=vm<.12;U loc;
  I E(0),N(0);I gE[6],gN[6],HE[6][6],HN[6][6];U E3,N3;
  I c54=I(5)/(I(4)*PI*PI),tp=I(2)*PI;
  size_t st=0;
  if(sing){st=1; // y3>=0: |1-e^{2 pi i v}|<=2 pi|v|; -(c54)(F-zeta3)>=0 dropped
    E=E-logI(tp*I(vm));}
  else N=N+c54*Z3;
  for(size_t t=st;t<TT.size();t++){const T&q=TT[t];I X(0),Y(0);U RX,RY;for(int i=0;i<3;i++)if(q.v[i]!=0){U av(fabs(q.v[i]));X=X+I(q.v[i])*x[i];Y=Y+I(q.v[i])*y[i];RX=RX+av*r[i];RY=RY+av*r[3+i];}D ymin=(Y-I(RY.v)).a;
    if(t){D yl=(tp*I(ymin)).a;if(yl>1){U qq=expU(-yl),bb=over(U(fabs(q.c))*(over(U(.12666)*qq*(U(1)+yl),detmin)+U(fabs(q.m))*qq),dn(1-qq.v));if(bb.v<1e-8||(bb.v<1e-6&&r[0]+r[1]+r[2]>.02)){loc=loc+bb;continue;}} // |F|<=q(1+a)/(1-q), |G|<=q/(1-q)
      if(ymin<=0){for(int i=0;i<6;i++)sc[i]=fabs(q.v[i%3])*r[i];return false;}} // series and tail below need |z|<=1; for t=0, y3>=0 on every box
    D k=floor(.5*(X.a+X.b)+.5);X=X-I(k);I co,si;cs(tp*X,co,si);I a=tp*Y;I e=expI(-a);C z{e*co,e*si};
    U y6=P2*RY,rho=P2*hypU(RX,RY),qm=U(e.b)*expU(y6.v),am=U(a.b)+y6;
    C w{I(1)-z.r,-z.i};D aw=dn(sqrt(max(0.,(w.r*w.r+w.i*w.i).a))),d=max(dn(1-qm.v),dn(aw-(rho*qm).v));
    if(d<=.02){for(int i=0;i<6;i++)sc[i]=fabs(q.v[i%3])*r[i];return false;}
    C iw=cinv(w);C L0=z*iw,Lm=L0*iw;C L1{-(logI(w.r*w.r+w.i*w.i)*I(.5)),-argI(w)};
    I s2r(0),s2i(0),s3r(0);C zn=z;U q0(e.b),qp=q0;int n=1,NM=t==0?200:60;
    for(;n<=NM;n++){I in=RF[n],i2=in*in;s2r=s2r+zn.r*i2;s2i=s2i+zn.i*i2;s3r=s3r+zn.r*i2*in;zn=zn*z;qp=qp*q0;if(qp.v<1e-18){n++;break;}}
    // |sum_{n>=M} z^n/n^s| <= 2|z|^M/(|1-z| M^s) for |z|<=1 (Abel)
    U t2=over(U(2)*qp,dn(aw*(D)(n*n))),t3=over(t2,n);s2r=s2r+I(-t2.v,t2.v);s2i=s2i+I(-t2.v,t2.v);s3r=s3r+I(-t3.v,t3.v);
    I F=s3r+a*s2r,Fx=-(tp*(s2i+a*L1.i)),Fy=-(tp*a*L1.r),tp2=tp*tp;
    I Fxx=-(tp2*(L1.r+a*L0.r)),Fyy=tp2*(a*L0.r-L1.r),Fxy=tp2*a*L0.i;
    I G=L1.r,Gx=-(tp*L0.i),Gy=-(tp*L0.r),Gxx=-(tp2*Lm.r),Gxy=tp2*Lm.i,Gyy=-Gxx;
    I A=c54*I(q.c),Bc=I(q.m*q.c);
    N=N+A*F;E=E+Bc*G;I aF[2]={A*Fx,A*Fy},aG[2]={Bc*Gx,Bc*Gy},f2[3]={A*Fxx,A*Fxy,A*Fyy},g2[3]={Bc*Gxx,Bc*Gxy,Bc*Gyy};
    for(int i=0;i<3;i++)if(q.v[i]!=0){for(int h=0;h<2;h++){gN[3*h+i]=gN[3*h+i]+I(q.v[i])*aF[h];gE[3*h+i]=gE[3*h+i]+I(q.v[i])*aG[h];}
      for(int j=0;j<3;j++)if(q.v[j]!=0)for(int h=0;h<2;h++)for(int g=0;g<2;g++){int p=3*h+i,s=3*g+j;if(p<=s){I u(q.v[i]*q.v[j]);HN[p][s]=HN[p][s]+u*f2[h+g];HE[p][s]=HE[p][s]+u*g2[h+g];}}}
    U l0=over(qm,d),lm=over(l0,d),r2=rho*rho,r3=r2*rho;
    N3=N3+magU(A)*(r3*(l0+am*lm)+U(3)*y6*r2*l0);
    E3=E3+over(magU(Bc)*r3*lm*(U(1)+qm),d);}
  I y1=y[0],y2=y[1],y3=y[2],p6=PI/I(6);E=E+p6*(y1+y2-y3)-I(P)-I(TAU)-I(loc.v);gE[3]=gE[3]+p6;gE[4]=gE[4]+p6;gE[5]=gE[5]-p6;
  I kk=I(-5)*p6,p=y1-y3,q=y2-y3;N=N+kk*y3*p*q;gN[3]=gN[3]+kk*y3*q;gN[4]=gN[4]+kk*y3*p;gN[5]=gN[5]+kk*(p*q-y3*(p+q));
  HN[3][4]=HN[3][4]+kk*y3;HN[3][5]=HN[3][5]+kk*(q-y3);HN[4][5]=HN[4][5]+kk*(p-y3);HN[5][5]=HN[5][5]+kk*(I(2)*y3-I(2)*p-I(2)*q);
  N3=N3+U(6)*magU(kk)*r[5]*(U(r[3])+r[5])*(U(r[4])+r[5]);
  I det=y1*y2-y3*y3,dg[6];dg[3]=y2;dg[4]=y1;dg[5]=I(-2)*y3;
  I h=det*E+N;D lb=h.a,dia[6];U E1,E2,Dm[6],ab[6],gg[6];
  for(int i=0;i<6;i++){I g=det*gE[i]+dg[i]*E+gN[i];gg[i]=magU(g)*r[i];lb=dn(lb-gg[i].v);E1=E1+magU(gE[i])*r[i];}
  for(int i=0;i<6;i++)for(int j=i;j<6;j++){I H=det*HE[i][j]+dg[i]*gE[j]+dg[j]*gE[i]+HN[i][j];if(i==3&&j==4)H=H+E;if(i==5&&j==5)H=H-I(2)*E;
    I rr=I(r[i])*I(r[j]);U m=magU(H*rr);E2=E2+U(i==j?1:2)*magU(HE[i][j]*rr);if(i==j){dia[i]=(H*rr).a;Dm[i]=m;}else{ab[i]=ab[i]+m;ab[j]=ab[j]+m;}}
  for(int i=0;i<6;i++)lb=dn(lb+.5*min(0.,dn(dia[i]-ab[i].v))); // Gershgorin in the scaled variables
  U Y1=U(B.c[3])+r[3],Y2=U(B.c[4])+r[4],Y3=U(fabs(B.c[5]))+r[5],dmax=Y1*Y2,D1=U(r[3])*Y2+U(r[4])*Y1+U(2)*r[5]*Y3,D2=U(2)*(U(r[3])*r[4]+U(r[5])*r[5]);
  U E2m=E2+E3,E1m=E1+E2+U(.5)*E3,H3=dmax*E3+U(3)*D1*E2m+U(3)*D2*E1m+N3;lb=dn(lb-over(H3,6).v);
  D rm=0;for(int i=0;i<6;i++)rm=max(rm,r[i]);
  for(int i=0;i<6;i++)sc[i]=gg[i].v+.5*(Dm[i].v+ab[i].v)+H3.v/2*r[i]/rm*.3; // heuristic
  LB=lb/(lb>0?dmax.v:detmin);return lb>0;}
int main(int n,char**v){P=atof(v[1]);RU=atof(v[2]);YMAX=atof(v[3]);D tmax=atof(v[4]);int nt=atoi(v[5]);tab();terms();
  if(YMAX!=10){puts("YMAX must be 10 (dyadic grid)");return 2;}
  if(n>6 && *v[6]=='x'){Box b;while(scanf("%lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf",b.c,b.c+1,b.c+2,b.c+3,b.c+4,b.c+5,b.r,b.r+1,b.r+2,b.r+3,b.r+4,b.r+5)==12){D sc[6];LB=-99;test(b,sc);printf("%.12f\n",LB);}return 0;}
  D cm=0;for(auto&q:TT)cm=max(cm,fabs(q.c)*max(1.,fabs(q.m)));if(cm>9e15){puts("coefficient not exact");return 2;}
  printf("terms %zu\n",TT.size());
  D lo[6]={-.5,-.5,0,.8125,.8125,0},hi[6]={.5,.5,.5,YMAX,YMAX,YMAX/2}; // y1>=sqrt3/2 enforced through |rho|>=1
  int n0[6]={4,4,2,8,8,8};vector<Box> S;
  for(int i=0;i<4*4*2*8*8*8;i++){if(n>6 && i%4!=atoi(v[6]))continue;int t=i;Box b;for(int j=0;j<6;j++){int k=t%n0[j];t/=n0[j];b.r[j]=(hi[j]-lo[j])/2/n0[j];b.c[j]=lo[j]+b.r[j]*(2*k+1);}S.push_back(b);}
  mutex mu;atomic<ll> ev(0),ex(0),ba(0),ok(0);atomic<int> act(0);atomic<bool> stop(false);D minr=9;ll left=0;struct timespec t0;clock_gettime(CLOCK_MONOTONIC,&t0);
  auto el=[&]{struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (t.tv_sec-t0.tv_sec)+1e-9*(t.tv_nsec-t0.tv_nsec);};
  auto work=[&]{vector<Box> L;while(!stop){if(L.empty()){lock_guard<mutex> g(mu);int k=min<size_t>(S.size(),64);for(int i=0;i<k;i++){L.push_back(S.back());S.pop_back();}if(k)act++;}
      if(L.empty()){if(act==0)return;this_thread::yield();continue;}
      while(!L.empty()&&!stop){Box b=L.back();L.pop_back();if(excl(b)){ex++;continue;}if(norm2max(b)<RU*RU*(1-1e-9)){ba++;continue;}ev++;D sc[6];
        if(test(b,sc)){ok++;continue;}int k=max_element(sc,sc+6)-sc;D R=b.r[k]/2;if(R<1e-9){puts("box too small");exit(1);}Box c=b;c.r[k]=b.r[k]=R; /* dyadic: exact */b.c[k]-=R;c.c[k]+=R;L.push_back(b);L.push_back(c);
        {lock_guard<mutex> g(mu);minr=min(minr,R);if(L.size()>200||(S.empty()&&L.size()>1))while(L.size()>1&&S.size()<256){S.push_back(L.front());L.erase(L.begin());}}
        if(el()>tmax)stop=true;}
      if(stop){lock_guard<mutex> g(mu);left+=L.size();
        if(!L.empty()){Box b=L.back();printf("open c");for(D x:b.c)printf(" %.4f",x);printf(" r");for(D x:b.r)printf(" %.5f",x);puts("");}}
      act--;}};
  vector<thread> th;for(int i=0;i<nt;i++)th.emplace_back(work);for(auto&t:th)t.join();left+=S.size();
  fprintf(stderr,"evaluated %lld excluded %lld ball %lld accepted %lld left %lld minr %.2e time %.1f\n",(ll)ev,(ll)ex,(ll)ba,(ll)ok,left,minr,el());
  printf("counts %lld %lld %lld %lld\n",(ll)ev,(ll)ex,(ll)ba,(ll)ok);
  if(n==6 && (ev!=1134778 || ex!=146245 || ba!=3937 || ok!=500490)) return 3; puts(left?"INCOMPLETE":"PROVED");return left?1:0;}
