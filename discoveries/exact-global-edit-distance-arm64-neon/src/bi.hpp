#pragma once
#include "strip.hpp"
#include <memory>

namespace bi {
using namespace strip;
inline int overlap(const int* x,const int* y,int lo,int hi,int n){
    int r=NINF;
    for(int k=lo;k<=hi;++k)r=max(r,x[k]+y[k]);
    return r>=n;
}
template<bool reverse>
inline int extend(const char* a,const char* b,int i,int k) {
    int off=reverse?-i-8:i;
    for(;;off+=reverse?-8:8){
        auto d=word(a+off)^word(b+off+k);
        if(d){
            if(reverse)return -off-8+__builtin_clzll(d)/8;
            return off+__builtin_ctzll(d)/8;
        }
    }
}
template<bool reverse,bool simd=true>
inline void advance(const char* a,const char* b,const int* __restrict x,int* __restrict y,int l,int r) {
    int k=l;
    constexpr int z=reverse?-1:1;
    if constexpr(simd){
        for(;k+3<=r;k+=4){
            auto t=vmaxq_s32(vld1q_s32(x+k),vld1q_s32(x+k+z));
            t=vmaxq_s32(vaddq_s32(t,vdupq_n_s32(1)),vld1q_s32(x+k-z));
            #pragma clang loop unroll(full)
            for(int h=0;h<4;++h)y[k+h]=extend<reverse>(a,b,t[h],k+h);
        }
    }
    for(;k<=r;++k)
        y[k]=extend<reverse>(a,b,max(x[k-z],max(x[k],x[k+z])+1),k);
}
// Precondition: both ends mismatch and neither string is empty.
template<bool simd=true>
int solve(S a,S b,int limit,Trace& tr,bool early=false) {
    int n=a.size(),m=b.size(),delta=m-n,cap=(limit+1)/2;
    if(abs(delta)>2*cap)return -1;
    const int pad=cap+8;
    int pitch=2*cap+5+abs(delta);
    size_t front_bytes=sizeof(int)*4*pitch;
    // Reverse coordinates use B+n as the origin before applying diagonal offsets.
    size_t size=front_bytes+n+max(n,m)+4*pad;
    alignas(64) char local[8192];
    std::unique_ptr<char[]> heap(size<=sizeof(local)?nullptr:new char[size]);
    char* base=heap?heap.get():local;
    char* A=base+front_bytes+pad,*B=A+n+2*pad;
    std::memcpy(A,a.data(),n);
    std::memcpy(B,b.data(),m);
    std::memset(A-pad,0,pad);std::memset(A+n,0,pad);
    std::memset(B-pad,1,pad);std::memset(B+m,1,pad);
    auto front=reinterpret_cast<int*>(base);
    std::fill_n(front,pitch*4,NINF);
    int* f=front+cap+2-min(0,delta),*r=f+pitch,*ft=r+pitch,*rt=ft+pitch;
    f[0]=0;r[delta]=0;
    for(int s=1;s<=cap;++s){
        advance<false,simd>(A,B,f,ft,-s,s);
        advance<true,simd>(A+n,B+n,r,rt,delta-s,delta+s);
        tr.work+=4*s+2;
        if(overlap(ft,rt,max(-s,delta-s),min(s,delta+s),n)){
            int d=2*s-overlap(ft,r,max(-s,delta-s+1),min(s,delta+s-1),n);
            return d<=limit?d:-1;
        }
        if(early && n>2200 && (s==48 || s==192)) {
            int progress=*std::max_element(ft-s,ft+s+1)+*std::max_element(rt+delta-s,rt+delta+s+1);
            if(progress*limit < 2*s*n)return -1;
        }
        std::swap(ft,f);std::swap(rt,r);
    }
    return -1;
}
} // namespace bi
