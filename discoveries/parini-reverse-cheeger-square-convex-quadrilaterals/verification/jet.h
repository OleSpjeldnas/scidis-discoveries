// Second-order jets and the bound h<=h4, h4=(P+sqrt(P^2-4A(kappa-pi)))/(2A).  theorem.md, secs. 2-3.
#pragma once
#include "iv.h"
// second-order forward differentiation in the four variables z, interval coefficients
struct J2{I v,g[4],h[10];J2(){}J2(I a):v(a){}};
static const int HI[4][4]={{0,1,2,3},{1,4,5,6},{2,5,7,8},{3,6,8,9}};
static inline J2 operator+(const J2&a,const J2&b){J2 r;r.v=a.v+b.v;for(int i=0;i<4;i++)r.g[i]=a.g[i]+b.g[i];for(int i=0;i<10;i++)r.h[i]=a.h[i]+b.h[i];return r;}
static inline J2 scl(I k,const J2&a){J2 r;r.v=k*a.v;for(int i=0;i<4;i++)r.g[i]=k*a.g[i];for(int i=0;i<10;i++)r.h[i]=k*a.h[i];return r;}
static inline J2 operator-(const J2&a,const J2&b){return a+scl(I(-1),b);}
static inline J2 operator*(const J2&a,const J2&b){J2 r;r.v=a.v*b.v;for(int i=0;i<4;i++)r.g[i]=a.v*b.g[i]+b.v*a.g[i];
  for(int i=0;i<4;i++)for(int j=i;j<4;j++){int k=HI[i][j];r.h[k]=a.v*b.h[k]+b.v*a.h[k]+a.g[i]*b.g[j]+a.g[j]*b.g[i];}return r;}
static inline J2 chain(const J2&a,I f,I f1,I f2){J2 r;r.v=f;for(int i=0;i<4;i++)r.g[i]=f1*a.g[i];
  for(int i=0;i<4;i++)for(int j=i;j<4;j++){int k=HI[i][j];r.h[k]=f1*a.h[k]+f2*(a.g[i]*a.g[j]);}return r;}
static inline J2 jsqrt(J2 a){I s=isqrt(a.v);if(!(a.v.lo>0))return chain(a,s,BAD,BAD);return chain(a,s,I(.5)/s,I(-.25)/(s*a.v));}
static inline I lift(I k,const I&a){return k*a;}
static inline J2 lift(I k,const J2&a){return scl(k,a);}
static inline I val(const I&a){return a;}static inline I val(const J2&a){return a.v;}
static inline I rt(const I&a){return isqrt(a);}static inline J2 rt(const J2&a){return jsqrt(a);}
static inline I rec(const I&a){return inv(a);}static inline J2 rec(const J2&a){I i=inv(a.v);return chain(a,i,-sqr(i),I(2)*sqr(i)*i);}
static inline bool pos(I a){return a.lo>0&&a.hi<1e100;}
// vertices 0=(0,0), 1=(a2,-b2), 2=(1,0), 3=(a1,b1), counter-clockwise; side j joins j and j+1
// cr[j] = |u x v| at vertex j, S=dy=2A.  Returns false (outputs unusable) unless every division and root is regular.
template<class T>static void lendot(const T*p,T*l2,T*dt){T o=T(I(1)),e1=o-p[0],e2=o-p[2],s1=p[1]*p[1],s2=p[3]*p[3];
  l2[0]=p[2]*p[2]+s2;l2[1]=e2*e2+s2;l2[2]=e1*e1+s1;l2[3]=p[0]*p[0]+s1;
  T m=p[1]*p[3];dt[0]=p[0]*p[2]-m;dt[1]=s2-p[2]*e2;dt[2]=e1*e2-m;dt[3]=s1-p[0]*e1;}
template<class T>static bool h4(const T*p,const T*cr,const T&S,T&h,T*l,T*ct){T l2[4],dt[4];lendot(p,l2,dt);
  for(int j=0;j<4;j++){if(!pos(val(l2[j])))return false;l[j]=rt(l2[j]);}
  for(int j=0;j<4;j++){T m=l[(j+3)&3]*l[j];               // cot(t/2)=(|u||v|+u.v)/(u x v)=(u x v)/(|u||v|-u.v)
    if(mid(val(dt[j]))>0){if(!pos(val(cr[j])))return false;ct[j]=(m+dt[j])*rec(cr[j]);}else{T d=m-dt[j];if(!pos(val(d)))return false;ct[j]=cr[j]*rec(d);}}
  T P=l[0]+l[1]+l[2]+l[3],q=(l[0]-l[1])+(l[2]-l[3]),D_=lift(I(2)*PI,S)+(ct[0]*ct[1])*(ct[2]*ct[3])*(q*q); // = P^2-4A(kappa-pi), sec. 2
  if(!pos(val(D_))||!pos(val(S)))return false;
  h=(P+rt(D_))*rec(S);return true;}
