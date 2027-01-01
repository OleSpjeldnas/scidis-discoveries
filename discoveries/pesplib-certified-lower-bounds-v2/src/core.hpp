// Instance loading, exact reduction, chordal completion. Own code, no dependencies.
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
constexpr int T=60; typedef int64_t i64;
constexpr i64 FIN_LIMIT=(i64)1<<48;
constexpr i64 INF_GUARD=(i64)1<<49;
constexpr i64 INF=(i64)1<<50;
typedef std::array<i64,T> Fn;
struct Arc{int id,u,v,L,U;i64 W;};
inline void fail_range(const char*msg){fprintf(stderr,"REJECT %s\n",msg);exit(1);}
inline Fn arcfn(const Arc&a){
  if(a.u==a.v||a.L>a.U||a.W<0||(__int128)a.W*(T-1)>=((__int128)1<<40))fail_range("arc range");
  Fn f;f.fill(INF);
  for(i64 D=a.L;D<=(i64)a.U&&D<(i64)a.L+T;D++){__int128 c=(__int128)a.W*(D-(i64)a.L);if(c>=FIN_LIMIT)fail_range("arcfn overflow");f[((D%T)+T)%T]=(i64)c;}
  return f;}
inline Fn revfn(const Fn&f){Fn g;for(int r=0;r<T;r++)g[r]=f[(T-r)%T];return g;}
inline Fn addfn(const Fn&a,const Fn&b){
  Fn g;for(int r=0;r<T;r++){if(a[r]>=INF||b[r]>=INF)g[r]=INF;else{__int128 s=(__int128)a[r]+b[r];if(s>=FIN_LIMIT)fail_range("addfn finite cost saturation");g[r]=(i64)s;}}
  return g;}
inline Fn conv(const Fn&f,const Fn&g){
  Fn h;for(int r=0;r<T;r++){i64 m=INF;for(int s=0;s<T;s++){i64 fs=f[s],gt=g[(r-s+T)%T];if(fs>=INF||gt>=INF)continue;__int128 sum=(__int128)fs+gt;if(sum>=FIN_LIMIT)fail_range("conv finite cost saturation");if((i64)sum<m)m=(i64)sum;}h[r]=m;}
  return h;}
struct Op{char k;int n,a,b,s;}; // E: eliminate n (nbrs a,b or 0). C: contract n into a, pi_n=pi_a+s
struct Inst{
  std::vector<Arc> arcs; std::map<int,std::map<int,Fn>> adj; std::vector<Op> ops; i64 cst=0;
  std::vector<std::array<Fn,2>> opf; // functions n->a, n->b at elimination (for primal back-substitution)
  void load(const char*p){std::ifstream f(p);if(!f.is_open())fail_range("cannot open instance");std::string l;std::set<int> ids;while(std::getline(f,l)){if(l.empty()||l[0]<'0'||l[0]>'9')continue;
    Arc a;long long w;if(sscanf(l.c_str(),"%d;%d;%d;%d;%d;%lld",&a.id,&a.u,&a.v,&a.L,&a.U,&w)!=6)fail_range("bad arc line");
    if(!ids.insert(a.id).second||a.u==a.v||a.L>a.U||w<0||(__int128)w*(T-1)>=((__int128)1<<40))fail_range("bad arc");
    a.W=w;arcs.push_back(a);}if(arcs.empty())fail_range("empty instance");}
  void add(int u,int v,const Fn&f){if(u==v)return;auto it=adj[u].find(v);Fn g=it==adj[u].end()?f:addfn(it->second,f);adj[u][v]=g;adj[v][u]=revfn(g);}
  void reduce(int check_den=16){
    if(check_den<1||check_den>1024)fail_range("bad check_den");
    __int128 tot_max=0;for(auto&a:arcs){tot_max+=(__int128)a.W*std::min<i64>(T-1,(i64)a.U-(i64)a.L);if((__int128)check_den*tot_max>=FIN_LIMIT)fail_range("scaled total cost range");}
    for(auto&a:arcs)add(a.u,a.v,arcfn(a));
    std::set<int> q;for(auto&k:adj)q.insert(k.first);
    while(!q.empty()){int n=*q.begin();q.erase(q.begin());auto it=adj.find(n);if(it==adj.end())continue;
      auto nb=it->second;
      if(nb.size()<=2){Op o{'E',n,0,0,0};std::array<Fn,2> of;int k=0;for(auto&e:nb){(k?o.b:o.a)=e.first;of[k++]=e.second;adj[e.first].erase(n);q.insert(e.first);}
        adj.erase(n);ops.push_back(o);opf.push_back(of);
        if(k==1){i64 mv=*std::min_element(of[0].begin(),of[0].end());if(mv>=INF_GUARD)fail_range("infeasible component");cst+=mv;if(cst>=FIN_LIMIT)fail_range("const range");}
        if(k==2)add(o.a,o.b,conv(revfn(of[0]),of[1]));continue;}
      for(auto&e:nb){int c=0,s=0;for(int r=0;r<T;r++)if(e.second[r]<INF)c++,s=r;
        if(c==1){int a=e.first; // pi_a=pi_n+s
          ops.push_back({'C',n,a,0,(T-s)%T});opf.push_back({});cst+=e.second[s];if(cst>=FIN_LIMIT)fail_range("const range");
          adj[a].erase(n);for(auto&g:nb)if(g.first!=a){adj[g.first].erase(n);Fn h;for(int r=0;r<T;r++)h[(r+T-s)%T]=g.second[r];add(a,g.first,h);q.insert(g.first);}
          adj.erase(n);q.insert(a);break;}}
    }}
};
struct Edge{int u,v;Fn c;bool real;}; // u eliminated before v; x=pi_v-pi_u ; indices in elimination positions
struct Tri{int ab,bc,ac;};
struct Chordal{int n=0;std::vector<int> node;std::vector<Edge> E;std::vector<Tri> Tr;std::vector<int> deg;
  void build(Inst&I,int maxdeg){ // cliques larger than maxdeg contribute only triangles closed by existing edges
    std::map<int,std::set<int>> H;for(auto&k:I.adj)for(auto&e:k.second)H[k.first].insert(e.first);
    n=H.size();std::map<int,int> pos;std::vector<std::vector<int>> N;
    while(!H.empty()){std::vector<std::pair<int,int>> d;for(auto&k:H)d.push_back({(int)k.second.size(),k.first});
      int m=std::min<int>(25,d.size());std::partial_sort(d.begin(),d.begin()+m,d.end());
      long best=1L<<60;int v=-1;for(int i=0;i<m;i++){long c=0;auto&S=H[d[i].second];for(auto a=S.begin();a!=S.end();++a){auto&Ha=H[*a];for(auto b=std::next(a);b!=S.end();++b)c+=!Ha.count(*b);}if(c<best)best=c,v=d[i].second;if(!c)break;}
      std::set<int> S=H[v];H.erase(v);pos[v]=node.size();node.push_back(v);N.push_back({S.begin(),S.end()});
      for(int a:S)H[a].erase(v);
      if((int)S.size()<=maxdeg)for(int a:S){auto&Ha=H[a];for(int b:S)if(a!=b)Ha.insert(b);}}
    std::vector<std::unordered_map<int,int>> id(n);
    for(int i=0;i<n;i++){deg.push_back(N[i].size());for(int&w:N[i])w=pos[w];std::sort(N[i].begin(),N[i].end());
      for(int w:N[i]){id[i][w]=E.size();Edge e;e.u=i;e.v=w;auto&A=I.adj[node[i]];auto it=A.find(node[w]);e.real=it!=A.end();if(e.real)e.c=it->second;else e.c.fill(0);E.push_back(e);}}
    for(int i=0;i<n;i++)for(size_t a=0;a<N[i].size();a++)for(size_t b=a+1;b<N[i].size();b++){auto it=id[N[i][a]].find(N[i][b]);
      if(it!=id[N[i][a]].end())Tr.push_back({id[i][N[i][a]],it->second,id[i][N[i][b]]});}
  }};
inline double now(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
template<class F>void par(int nt,size_t n,size_t chunk,F f){std::atomic<size_t> k{0};std::vector<std::thread> th;
  auto w=[&](int t){for(;;){size_t a=k.fetch_add(chunk);if(a>=n)break;f(t,a,std::min(n,a+chunk));}};
  for(int t=1;t<nt;t++)th.emplace_back(w,t);w(0);for(auto&t:th)t.join();}
