#pragma once
#include <algorithm>
#include <arm_neon.h>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <string_view>

namespace strip {
using std::min, std::max, std::vector;
using S=std::string_view;
struct Trace {
    int width=0,answer=-1,check=0;
    long long work=0;
};
constexpr int NINF=-10000000;
inline uint64_t word(const char* p) {
    uint64_t t;
    std::memcpy(&t,p,8);
    return t;
}
inline int lce(const char* a,const char* b,int i,int k,int n,int m) {
    int j=i+k;
    while (i<=n-8 && j<=m-8) {
        uint64_t d=word(a+i)^word(b+j);
        if(d) return i+__builtin_ctzll(d)/8;
        i+=8; j+=8;
    }
    while(i<n && j<m && a[i]==b[j]) {++i;++j;}
    return i;
}
inline unsigned key(const char* p) {
    return ((word(p)*0xd6e8feb86659fd93ULL)^(word(p+4)*0x9e3779b97f4a7c15ULL))>>50;
}
inline void trim(S& a,S& b) {
    int i=lce(a.data(),b.data(),0,0,a.size(),b.size());
    a.remove_prefix(i);b.remove_prefix(i);
    int j=0,n=a.size(),m=b.size();
    while(j<=n-8 && j<=m-8 && word(a.data()+n-8-j)==word(b.data()+m-8-j))j+=8;
    while(j<n && j<m && a[n-1-j]==b[m-1-j])++j;
    a.remove_suffix(j);b.remove_suffix(j);
}
} // namespace strip
