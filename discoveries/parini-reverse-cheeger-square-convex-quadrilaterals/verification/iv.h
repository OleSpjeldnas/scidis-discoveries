// Outward-rounded interval arithmetic on IEEE binary64 in round-to-nearest.
// Every basic operation returns r with |r-exact| <= 2^-53|r| + 2^-1075; up/dn
// move past that error (2.3e-16 > 2*2^-53, see theorem.md, "Rounding model").
#pragma once
#include <cmath>
#include <algorithm>
#include <limits>
typedef double D;
static_assert(std::numeric_limits<D>::is_iec559 && sizeof(D)==8,"binary64 required");
static const D UR=1.1102230246251566e-16; // 2^-53 (rounded up)
static inline D up(D x){return x+(std::fabs(x)*2.3e-16+1e-300);}
static inline D dn(D x){return x-(std::fabs(x)*2.3e-16+1e-300);}
struct I{D lo,hi;I():lo(0),hi(0){}I(D a):lo(a),hi(a){}I(D a,D b):lo(a),hi(b){}};
static const I BAD(-std::numeric_limits<D>::infinity(),std::numeric_limits<D>::infinity());
// An undefined endpoint (NaN) is replaced by the whole line, which encloses everything and fails every test.
static inline I ck(I r){return r.lo==r.lo&&r.hi==r.hi?r:BAD;}
static inline I operator+(I a,I b){return ck(I(dn(a.lo+b.lo),up(a.hi+b.hi)));}
static inline I operator-(I a){return I(-a.hi,-a.lo);}
static inline I operator-(I a,I b){return ck(I(dn(a.lo-b.hi),up(a.hi-b.lo)));}
static inline I operator*(I a,I b){D p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;
  if(!(p==p&&q==q&&r==r&&s==s))return BAD;
  return ck( I(dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s)))));}
static inline I inv(I a){if(!(a.lo>0||a.hi<0))return BAD;return ck(I(dn(1/a.hi),up(1/a.lo)));}
static inline I operator/(I a,I b){return a*inv(b);}
static inline I sqr(I a){if(!(a.lo==a.lo&&a.hi==a.hi))return BAD;D p=a.lo*a.lo,q=a.hi*a.hi;D m=std::max(p,q),n=(a.lo<=0&&a.hi>=0)?0:std::min(p,q);return I(std::max(0.0,dn(n)),up(m));}
static inline I isqrt(I a){if(!(a.lo==a.lo&&a.hi==a.hi))return BAD;return I(a.lo>0?std::max(0.0,dn(std::sqrt(a.lo))):0.0,up(std::sqrt(std::max(a.hi,0.0))));}
static inline I hull(I a,I b){return I(std::min(a.lo,b.lo),std::max(a.hi,b.hi));}
static inline I imax(I a,I b){return I(std::max(a.lo,b.lo),std::max(a.hi,b.hi));}
static inline D mag(I a){return std::max(std::fabs(a.lo),std::fabs(a.hi));}
static inline D mid(I a){return .5*(a.lo+a.hi);}
static inline D rad(I a){D m=mid(a);return up(std::max(up(a.hi-m),up(m-a.lo)));}
static inline I hypo(I a,I b){return isqrt(sqr(a)+sqr(b));}
// pi = 3.14159265358979323846...; the double 3.141592653589793 is 3.14159265358979311600
static const I PI(3.141592653589793,3.1415926535897936);
static const I J01(2.4048255576957,2.4048255576958); // first zero of J_0 (Krahn-Szego term only)
static const I SPI=isqrt(PI);
static const I CC=I(2)*sqr(PI)/sqr(I(2)+SPI);        // target constant 2 pi^2/(2+sqrt pi)^2
