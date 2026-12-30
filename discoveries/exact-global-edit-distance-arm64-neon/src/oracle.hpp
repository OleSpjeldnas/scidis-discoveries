#pragma once
#include <algorithm>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

inline void diagonal(uint16_t* __restrict z,const uint16_t* __restrict x,const uint16_t* __restrict y,
        const char* a,const char* b,int width){
    for(int t=0;t<width;++t){
        uint16_t gap=std::min(y[t],y[t+1])+1;
        uint16_t subst=x[t]+(a[t]!=b[t]);
        z[t]=std::min(gap,subst);
    }
}

// Independent, unrestricted Wagner-Fischer. No bands, trim, bounds, seeds, bit
// representation, reverse search, or comparison to other scores. D(i,j)<=55000.
inline int full_matrix(std::string_view a,std::string_view b){
    int n=a.size(),m=b.size();
    std::string rev(b.rbegin(),b.rend());
    std::vector<uint16_t> storage(3*(n+1));
    auto* x=storage.data();
    auto* y=x+n+1;
    auto* z=y+n+1;
    y[0]=0;
    for(int sum=1;sum<=n+m;++sum){
        if(sum<=n)z[sum]=sum;
        if(sum<=m)z[0]=sum;
        int first=std::max(1,sum-m),last=std::min(n,sum-1);
        if(first<=last)diagonal(z+first,x+first-1,y+first-1,a.data()+(first-1),rev.data()+(m-sum+first),last-first+1);
        std::swap(x,y);
        std::swap(y,z);
    }
    return y[n];
}
