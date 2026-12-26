// Double-double midpoint-radius numbers: the exact value lies within e of h+l.
// Used only to build the quadrature and basis tables.  Error constants: Joldes, Muller,
// Popescu, ACM TOMS 44 (2017), Alg. 6 (sum, rel. error < 3u^2+13u^3) and Alg. 12
// (product, rel. error <= 5u^2), u=2^-53; both are covered by 2^-102.
#pragma once
#include "iv.h"
struct X{D h,l,e;X():h(0),l(0),e(0){}X(D a):h(a),l(0),e(0){}X(D a,D b,D c):h(a),l(b),e(c){}};
static const D U2=1.9721522630525295e-31; // 2^-102
static inline D fup(D x){return x*1.000000000000001+1e-300;} // x>=0 after at most four roundings
static inline X operator-(X a){return X(-a.h,-a.l,a.e);}
static inline X operator+(X x,X y){D sh=x.h+y.h,z=sh-x.h,sl=(x.h-(sh-z))+(y.h-z);D th=x.l+y.l;z=th-x.l;D tl=(x.l-(th-z))+(y.l-z);
  D c=sl+th,vh=sh+c,vl=c-(vh-sh),w=tl+vl,h=vh+w,l=w-(h-vh);return X(h,l,fup(x.e+y.e+fup(std::fabs(h))*U2));}
static inline X operator-(X a,X b){return a+(-b);}
static inline X operator*(X x,X y){D ch=x.h*y.h,c1=std::fma(x.h,y.h,-ch),tl=x.l*y.l,t2=std::fma(x.h,y.l,tl),c2=std::fma(x.l,y.h,t2),c3=c1+c2,h=ch+c3,l=c3-(h-ch);
  D ax=fup(std::fabs(x.h)+std::fabs(x.l)),ay=fup(std::fabs(y.h)+std::fabs(y.l));return X(h,l,fup(fup(fup(ax*y.e)+fup(ay*x.e))+fup(fup(x.e*y.e)+fup(fup(std::fabs(h))*U2))));}
static inline D xmag(X a){return fup(fup(std::fabs(a.h)+std::fabs(a.l))+a.e);}
// reciprocal, certified a posteriori: |1/a-y| <= |1-a y|/|a|; lo<=|a| is rounded down after each subtraction
static inline X inv(X a){X y(1/a.h);y=y*(X(2)-a*y);y=y*(X(2)-a*y);y.e=0;D lo=dn(dn(std::fabs(a.h)-std::fabs(a.l))-a.e);if(!(lo>0&&std::isfinite(lo))){y.e=std::numeric_limits<D>::infinity();return y;}
  X r=X(1)-a*y;y.e=fup(xmag(r)/lo);return y;}
