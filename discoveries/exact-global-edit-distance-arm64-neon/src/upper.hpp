#pragma once
#include "bits.hpp"

namespace upper {
using namespace strip;
// A score upper bound from an arbitrary ordered subsequence of exact seed matches.
// No anchor is required to lie on an optimal path.
inline int large(S a,S b) {
    int n=a.size(),m=b.size(),big=max(n,m);
    if(min(n,m)<big/5)return big;
    Trace tr;
    int d=bits::bounded<4,0,true>(a,b,abs(n-m),tr);
    if(d<0)std::abort();
    return min(d,big);
}
inline int bridge(S a,S b) {
    trim(a,b);
    int n=a.size(),m=b.size(),d=m-n;
    if(!m||!n)return n+m;
    constexpr int cap=48;
    if(abs(d)>cap)return large(a,b);
    int storage[2*(2*cap+5)];
    int* x=storage+cap+2,*y=x+(2*cap+5);
    x[0]=0;
    for(int s=1;s<=cap;++s){
        x[-s-1]=x[-s]=x[s]=x[s+1]=NINF;
        for(int k=-s;k<=s;++k)
            y[k]=lce(a.data(),b.data(),max(x[k-1],max(x[k],x[k+1])+1),k,n,m);
        std::swap(x,y);
        if(abs(d)<=s && x[d]>=n)return s;
    }
    return large(a,b);
}
inline int chain(S a,S b) {
    constexpr int q=12, stride=9;
    int n=a.size(),m=b.size();
    int16_t table[16384]={};
    for(int i=0;i<=n-q;i+=stride){
        auto& t=table[key(a.data()+i)];
        t=t ? -1 : (i/stride+1);
    }
    vector<int> matched(n/stride+2,-1);
    for(int j=0;j<=m-q;++j){
        int t=table[key(b.data()+j)];
        if(t<=0)continue;
        int i=(t-1)*stride;
        if(word(a.data()+i)==word(b.data()+j)&&word(a.data()+i+4)==word(b.data()+j+4))
            matched[t]=matched[t]==-1?j:-2;
    }
    // Longest strictly increasing subsequence of unique target hits.
    vector<int> best,from(matched.size(),-1);
    for(int t=1;t<(int)matched.size();++t){
        int j=matched[t];
        if(j<0)continue;
        auto p=best.end();
        if(!best.empty() && matched[best.back()]>=j)
            p=std::lower_bound(best.begin(),best.end(),j,[&](int t,int k){return matched[t]<k;});
        if(p!=best.begin())from[t]=p[-1];
        if(p==best.end())best.push_back(t);
        else *p=t;
    }
    vector<int> hits;
    if(!best.empty())for(int t=best.back();t>=0;t=from[t])hits.push_back(t);
    std::reverse(hits.begin(),hits.end());
    // Prefer pairs of nearby collinear unique hits; isolated hits can be paralogs.
    int I=0,J=0,d=0;
    int lasti=-1,lastj=-1;
    for(int t:hits){
        int i=(t-1)*stride,j=matched[t];
        if(j<J || i<I)continue;
        if(lasti>=0 && j>=lastj && abs((j-lastj)-(i-lasti))<=12+(i-lasti)/5){
            d+=bridge(a.substr(I,lasti-I),b.substr(J,lastj-J));
            I=lasti+q;J=lastj+q;
        }
        if(i>=I&&j>=J){lasti=i;lastj=j;}
        else lasti=lastj=-1;
    }
    return min(max(n,m),d+bridge(a.substr(I),b.substr(J)));
}
} // namespace upper
