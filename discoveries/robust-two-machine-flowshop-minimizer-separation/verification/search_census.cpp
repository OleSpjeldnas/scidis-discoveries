// Small-instance search, deterministic sampling or exhaustive unlabeled boxes.
// Build with C++17. The frozen verifier handles independent labeled replay.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Job { int a,b,x,y; };
template<size_t N> using Instance = array<Job,N>;
template<size_t N> using Order = array<int,N>;
template<size_t N> vector<Order<N>> orders(){
    vector<Order<N>> v;
    Order<N> p{};
    for (size_t i=0;i<N;++i) p[i]=int(i);
    do { v.push_back(p); } while (next_permutation(p.begin(),p.end()));
    return v;
}
template<size_t N> int robust(const Instance<N>& jobs,const Order<N>& p){
    int a=0,b=0,x=0,y=0;
    array<int,N> suffix{};
    for (int i=int(N)-1;i>=0;--i){
        Job j=jobs[p[i]];
        b+=j.b; y=max(y,j.y); suffix[i]=b+y;
    }
    int r=0;
    for(size_t i=0;i<N;++i){
        Job j=jobs[p[i]];
        a+=j.a; x=max(x,j.x); r=max(r,a+x+suffix[i]);
    }
    return r;
}
template<size_t N> int nominal(const Instance<N>& jobs,const Order<N>& p){
    // Critical path expressed relative to total second-machine time.
    int diff=0,idle=0;
    for (int i:p){
        diff+=jobs[i].a;
        idle=max(idle,diff);
        diff-=jobs[i].b;
    }
    return idle;
}
template<size_t N> vector<int> grid(const Instance<N>& jobs,int Job::*key){
    vector<int> t{0};
    for(auto j:jobs) t.push_back(j.*key);
    sort(t.begin(),t.end());
    t.erase(unique(t.begin(),t.end()),t.end());
    return t;
}
template<size_t N> bool separates(const Instance<N>& jobs){
    static const auto perms=orders<N>();
    int opt=1000000000;
    static vector<int> rs(perms.size());
    for(size_t i=0;i<perms.size();++i)
        opt=min(opt,rs[i]=robust(jobs,perms[i]));
    auto xs=grid(jobs,&Job::x),ys=grid(jobs,&Job::y);
    for(int x:xs) for(int y:ys){
        auto adj=jobs;
        for(auto& j:adj){
            j.a+=max(j.x-x,0); j.b+=max(j.y-y,0);
        }
        int m=1000000000,h=m;
        for(size_t i=0;i<perms.size();++i){
            int f=nominal(adj,perms[i]);
            m=min(m,f);
            if(rs[i]==opt) h=min(h,f);
        }
        if(h==m) return false;
    }
    return true;
}
template<size_t N> struct Scan{
    uint64_t count=0,hits=0;
    int best=1000000000;
    Instance<N> jobs{},example{};
    vector<Job> types;
    void check(){
        ++count;
        if(!separates(jobs)) return;
        ++hits;
        int sum=0;
        for(Job j:jobs) sum+=j.a+j.b+j.x+j.y;
        if(sum<best){ best=sum; example=jobs; }
    }
    void enumerate(size_t i,size_t first){
        if(i==N){ check();return; }
        for(size_t k=first;k<types.size();++k){
            jobs[i]=types[k];
            enumerate(i+1,k);
        }
    }
    // The type list is sorted by total weight. Repetition of a type
    // is allowed. Even choosing that same type for every remaining job
    // cannot complete the instance once the break condition is true.
    void exact(size_t i,size_t first,int left){
        if(i==N){ if(!left) check();return; }
        for(size_t k=first;k<types.size();++k){
            auto j=types[k];
            int c=j.a+j.b+j.x+j.y;
            if(c*int(N-i)>left) break;
            jobs[i]=j;
            exact(i+1,k,left-c);
        }
    }
    void small_sums(){
        for(int c=2;c<=17-2*int(N-1);++c)
            for(int a=1;a<c;++a) for(int b=1;b<=c-a;++b)
                for(int x=0;x<=c-a-b;++x)
                    types.push_back({a,b,x,c-a-b-x});
        for(int s=2*int(N);s<=17;++s){
            count=hits=0;
            exact(0,0,s);
            cout<<N<<" "<<s<<" "<<count<<" "<<hits<<"\n";
        }
    }
    void run(int p,int x,int y,uint64_t draws,uint64_t seed){
        if(draws){
            mt19937_64 gen(seed);
            for(uint64_t i=0;i<draws && !hits;++i){
                for(auto& j:jobs)
                    j={1+int(gen()%p),1+int(gen()%p),int(gen()%(x+1)),int(gen()%(y+1))};
                check();
            }
        } else {
            for(int a=1;a<=p;++a) for(int b=1;b<=p;++b)
                for(int u=0;u<=x;++u) for(int v=0;v<=y;++v)
                    types.push_back({a,b,u,v});
            enumerate(0,0);
        }
        cerr<<"n="<<N<<" p="<<p<<" x="<<x<<" y="<<y<<" draws="<<draws
            <<" seed="<<seed<<" checked="<<count<<" hits="<<hits;
        if(hits){
            cerr<<" best_sum="<<best;
            cout<<N<<" 1 1\n";
            for(Job j:example) cout<<j.a<<" "<<j.b<<" "<<j.x<<" "<<j.y<<"\n";
        }
        cerr<<"\n";
    }
};
int main(int argc,char** argv){
    if(argc==2 && string(argv[1])=="sums"){
        cout<<"n sum checked separations\n";
        Scan<3>().small_sums(); Scan<4>().small_sums(); Scan<5>().small_sums();
        Scan<6>().small_sums(); Scan<7>().small_sums(); Scan<8>().small_sums();
        return 0;
    }
    if(argc!=7) throw invalid_argument("n maxP maxX maxY draws(0=box) seed");
    int n=stoi(argv[1]),p=stoi(argv[2]),x=stoi(argv[3]),y=stoi(argv[4]);
    auto draws=stoull(argv[5]),seed=stoull(argv[6]);
    if(p<1 || min(x,y)<0 || max({p,x,y})>1000) throw invalid_argument("bounds");
    switch(n){
        case 2: Scan<2>().run(p,x,y,draws,seed);break;
        case 3: Scan<3>().run(p,x,y,draws,seed);break;
        case 4: Scan<4>().run(p,x,y,draws,seed);break;
        case 5: Scan<5>().run(p,x,y,draws,seed);break;
        default: throw invalid_argument("n outside 2..5");
    }
    return 0;
}
