// Finite-element certificate on a parameter box.  theorem.md, sec. 6.
#pragma once
#include "fe.h"
#include "geo.h"
// phi_i(z)=q(z) beta_i(z)-g_i.(p(z)-p0) for i=0,1
static bool phi(const I*z,const D*p0,const D g[2][4],J2*o){J2 p[4],h;if(!h4z(z,p,h))return false;J2 q=scl(CC,h*h);
  for(int i=0;i<2;i++){J2 t=q*p[2*i+1];for(int j=0;j<4;j++)t=t-scl(I(g[i][j]),p[j]-J2(I(p0[j])));o[i]=t;}return true;}
struct FE{const Space&s;D z0[4],p[4];bool ok;D c0[2],g[2][4],lam,nrm;V u;
  I Gr[2][7][7],Sx[2][7][7];I Ixx[2],n2[2],ix2[2],M[2];
  FE(const Space&sp,const D*z):s(sp),ok(false){for(int k=0;k<4;k++)z0[k]=z[k];p[0]=z[0]+(1-z[1])*z[2];p[1]=(1-z[1])*z[3];p[2]=z[0]-z[1]*z[2];p[3]=z[1]*z[3];int Q=s.Q;
    {J2 y[4],cr[4],hh,l_[4],ct[4];for(int k=0;k<4;k++){y[k]=J2(I(p[k]));y[k].g[k]=I(1);}J2 o=J2(I(1));cr[0]=y[0]*y[3]+y[2]*y[1];cr[1]=y[3];cr[2]=(o-y[0])*y[3]+(o-y[2])*y[1];cr[3]=y[1];
      if(!h4(y,cr,y[1]+y[3],hh,l_,ct))return;J2 qj=scl(CC,hh*hh);D q=mid(qj.v);
      for(int i=0;i<2;i++){c0[i]=q*p[2*i+1];for(int j=0;j<4;j++)g[i][j]=p[2*i+1]*mid(qj.g[j])+(j==2*i+1?q:0);}
      int n=s.Nu;V K(n*n,0.),MM(n*n,0.);for(int i=0;i<2;i++){D a=p[2*i],b=p[2*i+1];for(int k=0;k<s.nu;k++)for(int l=0;l<s.nu;l++){int x=k*s.nu+l;D m=b*s.Mu[x];
          K[s.gu(i,k)*n+s.gu(i,l)]+=b*s.Kxx[x]+(s.Kyy[x]-a*(s.Kxy[x]+s.Kxy[l*s.nu+k])+a*a*s.Kxx[x])/b;MM[s.gu(i,k)*n+s.gu(i,l)]+=m;}}
      D sh=.93*q;Chol ch;for(int t=0;t<3;t++){V T=K;for(int k=0;k<n*n;k++)T[k]-=sh*MM[k];ch=Chol(T,n);if(ch.ok)break;sh*=t?0:.6;}if(!ch.ok)return;
      u.assign(n,0);u[0]=1;u[s.us]=.3;u[s.us+s.nu-s.us]=.3;V w(n);lam=0;for(int t=0;t<40;t++){for(int k=0;k<n;k++){D r=0;for(int l=0;l<n;l++)r+=MM[k*n+l]*u[l];w[k]=r;}
        D a=0,m=0;for(int k=0;k<n;k++)m+=w[k]*u[k];V y=w;ch.solve(y.data());for(int k=0;k<n;k++)a+=y[k]*w[k];D l=sh+m/a;D sc=1/std::sqrt(m);for(int k=0;k<n;k++)u[k]=y[k]*sc*(l-sh);if(std::fabs(l-lam)<1e-13*l)break;lam=l;}
      nrm=0;for(int k=0;k<n;k++)for(int l=0;l<n;l++)nrm+=u[k]*MM[k*n+l]*u[l];nrm*=lam;if(!(nrm>0&&nrm<1e300))return;}
    Fld ux[2],uy[2],A[2],t2[2];
    for(int i=0;i<2;i++){V c(s.nu);for(int k=0;k<s.nu;k++)c[k]=u[s.gu(i,k)];Fld uu=s.field(s.U,&c[0]);ux[i]=s.field(s.Ux,&c[0]);uy[i]=s.field(s.Uy,&c[0]);A[i]=s.field(s.A,&c[0]);
      t2[i]=comb(Q,{{1,&uy[i]},{-p[2*i],&ux[i]}});M[i]=s.ip(uu,uu);Ixx[i]=s.ip(ux[i],ux[i]);n2[i]=s.ip(t2[i],t2[i]);ix2[i]=s.ip(ux[i],t2[i]);}
    int n=s.Np;V B(n*n,0.);for(int i=0;i<2;i++){D a=p[2*i],b=p[2*i+1];for(int k=0;k<s.np;k++)for(int l=0;l<s.np;l++){int x=k*s.np+l;
        B[s.gp(i,k)*n+s.gp(i,l)]+=(s.Syy[x]-a*(s.Sxy[x]+s.Sxy[l*s.np+k])+(a*a+b*b)*s.Sxx[x])/b;}}
    Chol ch(std::move(B),n);if(!ch.ok)return;
    // directions: 0 constant, 1..4 delta_j, 5,6 unit increase of theta_1, theta_2
    Fld px[7][2],R1[7][2],R2[7][2];
    for(int d=0;d<7;d++){V r(n,0.);D th[2];for(int i=0;i<2;i++)th[i]=d==0?c0[i]:d<5?g[i][d-1]:(d-5==i);
      Fld T1[2],T2[2];for(int i=0;i<2;i++){bool ia=d==2*i+1,ib=d==2*i+2;
        if(d==0){T1[i]=comb(Q,{{p[2*i+1],&ux[i]},{th[i],&A[i]}});T2[i]=t2[i];}
        else{T1[i]=comb(Q,{{th[i],&A[i]},{ib?1.:0.,&ux[i]},{ia?1.:0.,&px[0][i]}});T2[i]=comb(Q,{{ia?-1.:0.,&ux[i]},{ib?1.:0.,&px[0][i]}});}
        D a=p[2*i],b=p[2*i+1],sg=i?-1:1;V x1(Q),x2(Q);for(int q=0;q<Q;q++){x2[q]=s.w[q]*T1[i].v[q]*sg/b;x1[q]=-s.w[q]*(a*T1[i].v[q]+b*T2[i].v[q])*sg/b;}
        for(int k=0;k<s.np;k++){D z=0;const D*X=&s.Px.t[k*Q],*Y=&s.Py.t[k*Q];for(int q=0;q<Q;q++)z+=X[q]*x1[q]+Y[q]*x2[q];r[s.gp(i,k)]+=z;}}
      ch.solve(&r[0]);
      for(int i=0;i<2;i++){V c(s.np);for(int k=0;k<s.np;k++)c[k]=(i?-1:1)*r[s.gp(i,k)];px[d][i]=s.field(s.Px,&c[0]);Fld py=s.field(s.Py,&c[0]);
        R1[d][i]=comb(Q,{{1,&T1[i]},{-1,&py},{p[2*i],&px[d][i]}});R2[d][i]=comb(Q,{{1,&T2[i]},{p[2*i+1],&px[d][i]}});}}
    for(int i=0;i<2;i++)for(int a=0;a<7;a++)for(int b=a;b<7;b++){Gr[i][a][b]=Gr[i][b][a]=s.ip(R1[a][i],R1[b][i])+s.ip(R2[a][i],R2[b][i]);Sx[i][a][b]=Sx[i][b][a]=s.ip(px[a][i],px[b][i]);}
    ok=true;}
  D res2()const{D r=0;for(int i=0;i<2;i++)r+=mid(Gr[i][0][0])/p[2*i+1];return r/nrm;}
  static I quad(const I (*G)[7],const I*c,int k0){I r(0);for(int a=k0;a<7;a++){r=r+G[a][a]*sqr(c[a]);I t(0);for(int b=a+1;b<7;b++)t=t+G[a][b]*c[b];r=r+I(2)*c[a]*t;}return r;}
  // relative certificate margin on box B (centre z0 need not be exact); >0 proves lambda_1>q on B
  D test(const Box&B,D lambdaTwo)const{if(!ok)return -2;I P[16][4],z[4],zc[4];D r[4];
    for(int v=0;v<16;v++){for(int k=0;k<4;k++)z[k]=I(v>>k&1?B.hi[k]:B.lo[k]);pmap(z,P[v]);if(!(P[v][1].lo>0&&P[v][3].lo>0))return -2;}
    for(int k=0;k<4;k++){z[k]=I(B.lo[k],B.hi[k]);zc[k]=I(z0[k]);r[k]=std::max(0.0,std::max(up(B.hi[k]-z0[k]),up(z0[k]-B.lo[k])));z[k]=hull(z[k],zc[k]);}
    J2 a[2],h[2];if(!phi(zc,p,g,a)||!phi(z,p,g,h))return -2;I off[2];
    for(int i=0;i<2;i++){I t=I(a[i].v.hi);for(int k=0;k<4;k++){t=t+I(mag(a[i].g[k]))*I(r[k])+I(.5)*I(std::max(0.0,h[i].h[HI[k][k]].hi))*sqr(I(r[k]));for(int l=k+1;l<4;l++)t=t+I(mag(h[i].h[HI[k][l]]))*I(r[k])*I(r[l]);}
      off[i]=I((t-I(c0[i])).hi);if(!(off[i].hi<1e200))return -2;}
    I d[16][7],Qv[16],Fv[16];D G=0,e2=0,qm=0;I E2(0);
    for(int v=0;v<16;v++){d[v][0]=I(1);for(int j=0;j<4;j++)d[v][j+1]=P[v][j]-I(p[j]);d[v][5]=off[0];d[v][6]=off[1];Qv[v]=I(0);Fv[v]=I(0);
      for(int i=0;i<2;i++){I th=I(c0[i])+off[i];for(int j=0;j<4;j++)th=th+I(g[i][j])*d[v][j+1];G=std::max(G,(th/P[v][2*i+1]).hi);I b(p[2*i+1]);
        Fv[v]=Fv[v]+b*Ixx[i]+n2[i]/b+d[v][2*i+2]*(Ixx[i]-n2[i]/sqr(b))-I(2)*d[v][2*i+1]*ix2[i]/b-th*M[i];Qv[v]=Qv[v]+quad(Gr[i],d[v],0)/P[v][2*i+1];}
      qm=std::max(qm,Qv[v].hi);}
    for(int i=0;i<2;i++){D m=0,n=0,bm=1e300;for(int v=0;v<16;v++){m=std::max(m,(sqr(d[v][2*i+1])+sqr(d[v][2*i+2])).hi);n=std::max(n,quad(Sx[i],d[v],1).hi);bm=std::min(bm,P[v][2*i+1].lo);}E2=E2+I(m)*I(n)/I(bm);}
    e2=std::max(E2.hi,0.0);I ka=I(1)-I(G)/I(lambdaTwo);if(!(ka.lo>0))return -1;
    D tau=std::min(1e6,std::max(1e-9,std::sqrt(e2/std::max(qm,1e-300))));D m=1e300;
    for(int v=0;v<16;v++)m=std::min(m,(I(ka.lo)*Fv[v]-(I(1)+I(tau))*Qv[v]-(I(1)+inv(I(tau)))*I(e2)).lo);
    return m/nrm;}};
