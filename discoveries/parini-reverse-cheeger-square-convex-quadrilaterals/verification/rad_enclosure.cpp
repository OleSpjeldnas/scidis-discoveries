// Checks that [mid(a)-rad(a), mid(a)+rad(a)] contains a, for iv.h as used by the cover.
// Differences are compared exactly: lo, hi and the computed midpoint m are integers times a common
// power of two, so hi-m and m-lo are exact in 128-bit integers. Includes adjacent endpoints.
// Build: c++ -std=c++17 -O2 -ffp-contract=off -I. rad_enclosure.cpp -o rad_enclosure
#include "iv.h"
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <random>
typedef __int128 Z;
static Z fix(D x,int e){int k;D f=std::frexp(x,&k);if(x==0)return 0;int s=k-53-e;Z v=(Z)(int64_t)std::ldexp(f,53);if(s<0)std::abort();return v<<s;}
int main(){std::mt19937_64 g(1);std::uniform_real_distribution<D> u(-1,1);long n=0,bad=0,end=0;
  for(long i=0;i<20000000;i++){int e=(int)(g()%41)-20;D lo=std::ldexp(u(g),e),hi=lo;int k=g()%4;
    if(k==3)hi=lo+std::fabs(lo)*std::ldexp(std::fabs(u(g)),-(int)(g()%50));
    else for(int j=0;j<=k;j++)hi=std::nextafter(hi,1e300);
    I a(lo,hi);D m=mid(a),r=rad(a);if(std::min(std::fabs(lo),std::fabs(hi))<std::ldexp(1.,-28)||!(hi>=lo))continue; // both endpoints are multiples of 2^-81
    int E=-81;Z L=fix(lo,E),H=fix(hi,E),M=fix(m,E);Z d=H-M>M-L?H-M:M-L;
    // smallest r allowed: compare d*2^E <= r, with r possibly below the fixed point; scale r up
    D rs=std::ldexp(r,-E);bool ok=rs>=1e38||(Z)std::floor(rs)>=d;n++;end+=(m==lo||m==hi);bad+=!ok;}
  printf("intervals tested %ld, computed midpoint equal to an endpoint %ld, enclosure failures %ld\n",n,end,bad);return bad!=0;}
