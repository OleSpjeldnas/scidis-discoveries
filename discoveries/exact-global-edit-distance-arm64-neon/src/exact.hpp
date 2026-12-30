#pragma once
#include "bi.hpp"
#include "upper.hpp"
namespace exact {
using namespace strip;
// Unit global edit distance, uppercase A/C/G/T only, lengths through 55,000.
template<int prune=2,int lanes=12>
int distance(S a,S b,Trace& tr) {
    trim(a,b);
    if(a.empty()||b.empty())return int(a.size()+b.size());
    int n=a.size(),m=b.size(),len=max(n,m);
    int limit=min(len,135+len/29);
    if(abs(n-m)<=limit) {
        tr.width=limit;
        int d=bi::solve(a,b,limit,tr,true);
        if(d>=0){tr.check=1;return d;}
    }
    tr.work=0;
    tr.check=2;
    int x=upper::chain(a,b);
    tr.answer=x;
    int d=bits::bounded<lanes,prune>(a,b,x,tr);
    if(d<0)std::abort(); // The constructive upper bound must succeed.
    return d;
}
} // namespace exact
