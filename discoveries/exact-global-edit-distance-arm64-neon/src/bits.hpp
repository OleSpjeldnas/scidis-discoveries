#pragma once
#include "strip.hpp"
#include <bit>
#include "hint.hpp"
namespace bits {
using namespace strip;
using U=uint64_t;
using V=uint64x2_t;
inline int mapchar(char x){return (x>>1)&3;} // A C G T -> 0 1 3 2
inline V inv(V x) { return vreinterpretq_u64_u32(vmvnq_u32(vreinterpretq_u32_u64(x))); }
struct Step {
    V pv=vdupq_n_u64(~0ull),mv={},ph={},mh={};
    inline void update(V eq,V pos,V neg){
        V xv=eq|mv;
        eq|=vshrq_n_u64(neg,63);
        V xh=(((pv&eq)+pv)^pv)|eq;
        ph=mv|inv(xh|pv);
        mh=xh&pv;
        V pp=vsriq_n_u64(vshlq_n_u64(ph,1),pos,63);
        V mm=vsriq_n_u64(vshlq_n_u64(mh,1),neg,63);
        pv=mm|inv(xv|pp);
        mv=pp&xv;
    }
};
template<int lanes,int prune=0,bool sloped=false>
int bounded(S a,S b,int k,Trace& tr){
    static_assert(lanes%2==0);
    constexpr int groups=lanes/2, H=lanes*64;
    int n=a.size(),m=b.size(),delta=m-n;
    if(abs(delta)>k)return -1;
    if(!m || !n)return max(n,m);
    int lo=-((k-delta)/2),hi=(k+delta)/2;
    vector<V> buf(m+2*lanes+4);
    V *h=buf.data()+lanes;
    vector<unsigned char> storage(m+2*lanes+4);
    auto* z=storage.data()+lanes;
    for(int j=1;j<=m;j++)z[j]=4*mapchar(b[j-1])+(j>1?mapchar(b[j-2]):0);
    z[m+1]=mapchar(b[m-1]);
    int left=0,right=0,score=0,leftscore=0;
    hint::Hint guide(a,b,k,H,prune==2);
    if(prune && guide.suffix(0,0)>k)return -1;
    for(int i=0;i<n;i+=H){
        int len=min(n-i,H),start=max(0,i+lo),stop=min(m,i+len+hi);
        if constexpr(sloped) {
            static_assert(prune==0);
            start=max(0,int((int64_t(i)*m)/n)-40);
            stop=min(m,int((int64_t(i+len)*m)/n)+40);
        }
        if constexpr(prune) {
            start=left;
            stop=min(m,i+len+guide.reach(i/H+1,right-i,score,k));
            if(left==m) {
                int d=leftscore+n-i;
                return d<=k?d:-1;
            }
        }
        int width=stop-start;
        if(width<=0)std::abort();
        tr.work+=width*lanes;
        for(int j=right+1;j<=stop;++j)h[j]=V{0,~0ull};
        score+=stop-right;
        right=stop;
        U mask[lanes][4]={};
        for(int l=0;l<len;++l)mask[l/64][mapchar(a[i+l])]|=U(1)<<(l%64);
        V eq[groups][16];
        for(int g=0;g<groups;g++)
            for(int code=0;code<16;code++)eq[g][code]=V{mask[2*g][code/4],mask[2*g+1][code%4]};
        Step state[groups];
        // At tick j, lane l advances column j-l. Zero inputs hold unopened lanes.
        auto tick=[&](int j,bool startup) __attribute__((always_inline)) {
            V prevp=h[j],prevm=vdupq_laneq_u64(prevp,0);
            #pragma clang loop unroll(full)
            for(int g=0;g<groups;++g){
                auto& x=state[g];
                V p=vextq_u64(prevp,x.ph,1),r=vextq_u64(prevm,x.mh,1);
                prevp=x.ph;prevm=x.mh;
                V e=eq[g][z[j-2*g]];
                if(startup && j-2*g<=start+1) {
                    e[1]=0;
                    if(j-2*g<=start)e[0]=0;
                }
                x.update(e,p,r);
            }
            h[j-lanes+1]=vzip2q_u64(state[groups-1].mh,state[groups-1].ph);
        };
        for(int j=start+1;j<min(start+lanes,stop);++j)tick(j,true);
        for(int j=start+lanes;j<stop;++j)tick(j,false);
        for(int l=0;l<lanes;++l){
            tick(stop+l,stop+l<start+lanes);
            int used=std::clamp(len-64*l,0,64);
            U take=used==64?~0ull:((U(1)<<used)-1);
            score+=std::popcount(U(state[l/2].pv[l%2])&take)-std::popcount(U(state[l/2].mv[l%2])&take);
        }
        if constexpr(prune){
            auto grad=[&](int j) {return int(h[j][1]>>63)-int(h[j][0]>>63);};
            leftscore+=len;
            while(left<=right) {
                int x=left-i-len;
                if(x>=lo && leftscore+guide.suffix(i/H+1,x)<=k)break;
                leftscore+=grad(++left);
            }
            while(right>=left){
                int x=right-i-len;
                if(score+guide.suffix(i/H+1,x)<=k)break;
                score-=grad(right--);
            }
            if(right<left)return -1;
        }
    }
    if(right!=m)return -1;
    if constexpr(sloped)return score;
    return score<=k?score:-1;
}
} // namespace bits
