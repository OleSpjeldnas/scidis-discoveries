#pragma once
#include "strip.hpp"

namespace hint {
using namespace strip;
using U=uint64_t;
// Conservative lower bound on remaining cost by coarse diagonal class.
struct Hint {
    static constexpr int W=128, q=6, D=1<<(q*2), terms=D/64;
    int n,m,delta,lo,hi,P;
    vector<int> bound;
    struct Set {
        U u[terms]={};
        void set(int word){u[word/64]|=U(1)<<(word%64);}
        void merge(const Set& other){for(int j=0;j<terms;++j)u[j]|=other.u[j];}
        int missed(const Set& b)const{
            uint8x16_t acc={};
            for(int j=0;j<terms;j+=2){
                auto x=vbicq_u64(vld1q_u64(u+j),vld1q_u64(b.u+j));
                acc=vaddq_u8(acc,vcntq_u8(vreinterpretq_u8_u64(x)));
            }
            return vaddlvq_u8(acc);
        }
    };
    static int code(char c){return (c>>1)&3;}
    int p(int k)const{return (k-lo)/W;}
    int base(int j)const{return lo+j*W;}
    int gap(int j)const{return max(0,max(base(j)-delta,delta-(base(j)+W-1)));}
    Hint(S a,S b,int k,int H,bool seeds):n(a.size()),m(b.size()),delta(m-n),
        lo(-((k-delta)/2)),hi((k+delta)/2),P(p(hi)+1),
        bound((1+(n+H-1)/H)*P,0){
        const int rows=(n+H-1)/H;
        if(!seeds) return;
        int *last=bound.data()+rows*P;
        for(int j=0;j<P;++j)last[j]=gap(j);
        vector<Set> window((m-lo)/W+2);
        // Group target word starts at boundaries congruent to lo mod W.
        unsigned z=0;
        for(int j=0;j<m;++j){
            z=((z<<2)|code(b[j]))&(D-1);
            if(j>=q-1)window[p(j-q+1)].set(z);
        }
        // Every possible zero-cost seed fit lies within this many target buckets
        // unless the length-change cost alone already covers the whole bound.
        int range=(W+H+H/q+W-1)/W;
        int count=window.size();
        for(int j=0;j<count;++j)
            for(int r=j+1;r<min(count,j+range);++r)window[j].merge(window[r]);
        const Set empty{};
        vector<int> from(P),to(P);
        for(int i=rows-1;i>=0;--i){
            int* cur=bound.data()+i*P,*next=cur+P;
            Set set{};
            int end=min(n,(i+1)*H);
            for(int s=i*H;s<=end-q;s+=q) {
                int v=0;
                for(int l=0;l<q;l++)v=4*v+code(a[s+l]);
                set.set(v);
            }
            for(int j=0;j<P;++j)from[j]=j?min(next[j],from[j-1]+W):next[j];
            for(int j=P-1;j>=0;--j)to[j]=j+1<P?min(next[j],to[j+1]+W):next[j];
            for(int j=0;j<P;++j) {
                int t=i*(H/W)+j;
                int c=set.missed(t<count?window[t]:empty);
                int h=next[j]+c;
                if(j>0)h=min(h,next[j-1]+c);
                if(j+1<P)h=min(h,next[j+1]+c);
                if(j>1)h=min(h,from[j-2]+W);
                if(j+2<P)h=min(h,to[j+2]+W);
                cur[j]=max(gap(j),h);
            }
            // Keep lower bounds W-Lipschitz as a function of the bucket index.
            for(int j=1;j<P;++j)cur[j]=min(cur[j],cur[j-1]+W);
            for(int j=P-2;j>=0;--j)cur[j]=min(cur[j],cur[j+1]+W);
        }
    }
    int suffix(int row,int offset)const {
        return max(abs(offset-delta),bound[row*P+p(offset)]);
    }
    // At boundary row i the rightmost surviving column has score g at offset x.
    // Any feasible next offset y>=x costs at least g+y-x up to that row.
    int reach(int row,int x,int g,int k)const{
        int best=x;
        for(int j=p(x);j<P;++j){
            int available=k-g+x-bound[row*P+j];
            if(available<base(j))break;
            best=max(best,min(base(j)+W-1,available));
        }
        return min(best,hi);
    }
};
} // namespace hint
