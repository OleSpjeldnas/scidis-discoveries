// Exact (soft) min-sum DP on a shift-invariant cluster of treewidth <= 3 over Z_60, with in-pass coordinate updates.
#pragma once
#include "core.hpp"
#include <memory>
#include <mutex>
struct V{float a[T];float&operator[](int i){return a[i];}const float&operator[](int i)const{return a[i];}};
struct M2{float a[T][T];}; // table (first index = offset of first scope node, second = second), both relative to the anchor
static inline float fl(float x){int32_t i;memcpy(&i,&x,4);int32_t e=(i-0x3f3504f3)>>23;i-=e<<23;float m;memcpy(&m,&i,4);float z=(m-1)/(m+1),y=z*z;return e*0.693147181f+2*z*(1+y*(.333333333f+y*(.2f+y*(.142857143f+y*.111111111f))));}
static inline V rv(const V&g){V t;t[0]=g[0];for(int r=1;r<T;r++)t[r]=g[T-r];return t;}
static inline float mn(const V&v){float m=v[0];for(int r=1;r<T;r++)m=std::min(m,v[r]);return m;}
static inline void addto(V&x,const V&y){for(int r=0;r<T;r++)x[r]+=y[r];}
static inline void sub(V&x,const V&y){for(int r=0;r<T;r++)x[r]-=y[r];}
static inline void cv(const V&f,const V&g,V&h,float eps){float D[2*T];memcpy(D,g.a,sizeof(V));memcpy(D+T,g.a,sizeof(V));V b;for(int r=0;r<T;r++)b[r]=1e30f;
  for(int s=0;s<T;s++){float a=f[s];const float*q=D+T-s;for(int r=0;r<T;r++)b[r]=std::min(b[r],a+q[r]);}
  if(eps<=0){h=b;return;}float H[T]={0},ie=.125f/eps;
  for(int s=0;s<T;s++){float a=f[s];const float*q=D+T-s;for(int r=0;r<T;r++){float x=std::max(0.f,1+(b[r]-a-q[r])*ie);x*=x;x*=x;H[r]+=x*x;}}
  for(int r=0;r<T;r++)h[r]=b[r]-eps*fl(H[r]);}
struct EdgeS{int u,v;V c,r;Fn ex;};
struct Clq{int v,s;int S[3];std::vector<int> m[3];std::vector<int> cp[3],ct[3];V h[3];std::unique_ptr<M2> t[3],mu3;V mu2;bool ht[3];};
// pair i: function of pi_{S[i]}-pi_v. triple ij: 0=(0,1) 1=(0,2) 2=(1,2). m[i]: message indices (sign via orientation)
struct Clu{std::vector<int> e;std::vector<V> m;std::vector<int> ord;std::vector<Clq> Q;std::vector<char> fwd;double gain=0;int age=0;int n3=0;};
static const int TI[3]={0,0,1},TJ[3]={1,2,2};
// Eliminates greedily nodes of degree<=wid. Returns false if stuck. With c!=null, fills structure.
static bool build(const std::vector<EdgeS>&E,const std::vector<int>&es,int wid,Clu*c){
  static thread_local std::unordered_map<int,int> id;id.clear();std::vector<std::vector<int>> A;std::vector<int> nm;
  auto gi=[&](int x){auto it=id.find(x);if(it!=id.end())return it->second;int q=nm.size();id[x]=q;nm.push_back(x);A.push_back({});return q;};
  std::vector<std::pair<int,int>> ep;for(int e:es){int a=gi(E[e].u),b=gi(E[e].v);A[a].push_back(b);A[b].push_back(a);ep.push_back({a,b});}
  int n=nm.size(),left=n;std::vector<int> pos(n,-1);std::vector<std::vector<int>> st(wid+1);for(int i=0;i<n;i++)if((int)A[i].size()<=wid)st[A[i].size()].push_back(i);
  std::vector<int> order;std::vector<std::array<int,4>> sep;
  for(;;){int v=-1;for(int d=0;d<=wid&&v<0;d++)while(!st[d].empty()){int x=st[d].back();st[d].pop_back();if(pos[x]<0&&(int)A[x].size()==d){v=x;break;}}if(v<0)break;
    pos[v]=order.size();order.push_back(v);left--;std::array<int,4> s{(int)A[v].size(),-1,-1,-1};for(size_t i=0;i<A[v].size();i++)s[i+1]=A[v][i];sep.push_back(s);
    for(int a:A[v]){auto&L=A[a];L.erase(std::find(L.begin(),L.end(),v));}
    for(size_t i=0;i<A[v].size();i++)for(size_t j=i+1;j<A[v].size();j++){int a=A[v][i],b=A[v][j];if(std::find(A[a].begin(),A[a].end(),b)==A[a].end())A[a].push_back(b),A[b].push_back(a);}
    for(int a:A[v])if((int)A[a].size()<=wid)st[A[a].size()].push_back(a);}
  if(left)return false;if(!c)return true;
  c->Q.clear();c->Q.resize(n);c->ord.clear();for(int i=0;i<n;i++)c->ord.push_back(nm[order[i]]);c->fwd.assign(es.size(),0);c->n3=0;
  for(int i=0;i<n;i++){Clq&q=c->Q[i];q.v=order[i];q.s=sep[i][0];int s[3];for(int j=0;j<q.s;j++)s[j]=pos[sep[i][j+1]];std::sort(s,s+q.s);for(int j=0;j<q.s;j++)q.S[j]=s[j];q.v=i;for(int j=0;j<3;j++)q.ht[j]=false;if(q.s==3)c->n3++;}
  auto fp=[&](Clq&q,int w){for(int j=0;j<q.s;j++)if(q.S[j]==w)return j;abort();};
  for(size_t i=0;i<es.size();i++){int a=pos[ep[i].first],b=pos[ep[i].second];int lo=std::min(a,b);Clq&q=c->Q[lo];q.m[fp(q,std::max(a,b))].push_back(i);c->fwd[i]=a==lo;}
  for(int i=0;i<n;i++){Clq&q=c->Q[i];if(q.s==2){Clq&p=c->Q[q.S[0]];p.cp[fp(p,q.S[1])].push_back(i);}
    if(q.s==3){Clq&p=c->Q[q.S[0]];int x=fp(p,q.S[1]),y=fp(p,q.S[2]);int k=x==0?(y==1?0:1):2;p.ct[k].push_back(i);p.ht[k]=true;}}
  return true;}
struct Work{std::vector<std::unique_ptr<M2>> pool;std::unique_ptr<M2> get(){if(pool.empty())return std::make_unique<M2>();auto p=std::move(pool.back());pool.pop_back();return p;}void put(std::unique_ptr<M2>&p){if(p)pool.push_back(std::move(p));}};
// Generic 3-variable kernel: potentials h0(y0)+h1(y1)+h2(y2)+t01(y0,y1)+t02(y0,y2)+t12(y1,y2)+w(y1-y0,y2-y0). Any may be null.
struct Pot{const V*h[3];const M2*t[3];const M2*w;};
// calls row(y0,y1,base,vec) with cost over y2 = base+vec[y2]
template<class F>static inline void rows(const Pot&P,F f){alignas(16) float vec0[T],vec[T];for(int y0=0;y0<T;y0++){
    for(int k=0;k<T;k++)vec0[k]=(P.h[2]?(*P.h[2])[k]:0)+(P.t[1]?P.t[1]->a[y0][k]:0);
    for(int y1=0;y1<T;y1++){float b=(P.h[0]?(*P.h[0])[y0]:0)+(P.h[1]?(*P.h[1])[y1]:0)+(P.t[0]?P.t[0]->a[y0][y1]:0);
      if(P.t[2]){const float*g=P.t[2]->a[y1];for(int k=0;k<T;k++)vec[k]=vec0[k]+g[k];}else memcpy(vec,vec0,sizeof vec);
      if(P.w){const float*g=P.w->a[(y1-y0+T)%T];int s=y0;for(int k=0;k<s;k++)vec[k]+=g[k-s+T];for(int k=s;k<T;k++)vec[k]+=g[k-s];}
      f(y0,y1,b,vec);}}}
static inline float p8(float x){x=x>0?x:0;x*=x;x*=x;return x*x;}
// marginal onto variable i (excluding nothing)
static void marg1(const Pot&P,int i,V&o,float eps){V b;for(int r=0;r<T;r++)b[r]=1e30f;
  rows(P,[&](int y0,int y1,float c,const float*v){if(i==2){for(int k=0;k<T;k++)b[k]=std::min(b[k],c+v[k]);}else{float m=1e30f;for(int k=0;k<T;k++)m=std::min(m,v[k]);int j=i?y1:y0;b[j]=std::min(b[j],c+m);}});
  if(eps>0){float H[T]={0},ie=.125f/eps;rows(P,[&](int y0,int y1,float c,const float*v){if(i==2){for(int k=0;k<T;k++)H[k]+=p8(1+(b[k]-c-v[k])*ie);}else{int j=i?y1:y0;float a=1+(b[j]-c)*ie,s=0;for(int k=0;k<T;k++)s+=p8(a-v[k]*ie);H[j]+=s;}});for(int r=0;r<T;r++)b[r]-=eps*fl(H[r]);}o=b;}
// marginal onto pair k=(0,1),(0,2),(1,2) or difference table (k=3): (y1-y0,y2-y0)
static void marg2(const Pot&P,int k,M2&o,float eps){for(auto&r:o.a)for(float&x:r)x=1e30f;
  auto tgt=[&](int y0,int y1){return k==1?o.a[y0]:k==2?o.a[y1]:nullptr;};
  static thread_local float H[T][T];
  rows(P,[&](int y0,int y1,float c,const float*v){if(k==0){float m=1e30f;for(int q=0;q<T;q++)m=std::min(m,v[q]);o.a[y0][y1]=c+m;}
    else if(k<3){float*z=tgt(y0,y1);for(int q=0;q<T;q++)z[q]=std::min(z[q],c+v[q]);}
    else{float*z=o.a[(y1-y0+T)%T];for(int q=0;q<y0;q++)z[q-y0+T]=std::min(z[q-y0+T],c+v[q]);for(int q=y0;q<T;q++)z[q-y0]=std::min(z[q-y0],c+v[q]);}});
  if(eps<=0)return;memset(H,0,sizeof H);float ie=.125f/eps;
  rows(P,[&](int y0,int y1,float c,const float*v){if(k==0){float a=1+(o.a[y0][y1]-c)*ie,s=0;for(int q=0;q<T;q++)s+=p8(a-v[q]*ie);H[y0][y1]=s;}
    else if(k<3){const float*z=tgt(y0,y1);float*h=H[k==1?y0:y1];for(int q=0;q<T;q++)h[q]+=p8(1+(z[q]-c-v[q])*ie);}
    else{int d=(y1-y0+T)%T;const float*z=o.a[d];float*h=H[d];for(int q=0;q<y0;q++)h[q-y0+T]+=p8(1+(z[q-y0+T]-c-v[q])*ie);for(int q=y0;q<T;q++)h[q-y0]+=p8(1+(z[q-y0]-c-v[q])*ie);}});
  for(int i=0;i<T;i++)for(int j=0;j<T;j++)o.a[i][j]-=eps*fl(H[i][j]);}
// 2-variable clique with optional triple t01 and outside w(y1-y0)
static void two(const V*h0,const V*h1,const M2*t,const V*w,int k,V&o,M2*O,float eps){ // k=0,1: marginal; 2: difference; 3: pair table (no min)
  if(k==3){for(int i=0;i<T;i++)for(int j=0;j<T;j++)O->a[i][j]=(*h0)[i]+(*h1)[j]+(w?(*w)[(j-i+T)%T]:0);return;}
  if(!t){if(k==2)cv(rv(*h0),*h1,o,eps);else if(k==0)cv(*h1,rv(*w),o,eps);else cv(*h0,*w,o,eps);return;}
  V b;for(int r=0;r<T;r++)b[r]=1e30f;float H[T]={0};for(int pass=0;pass<(eps>0?2:1);pass++){float ie=eps>0?.125f/eps:0;
    for(int i=0;i<T;i++)for(int j=0;j<T;j++){int d=j-i<0?j-i+T:j-i;float x=t->a[i][j]+(k==0?0:(*h0)[i])+(k==1?0:(*h1)[j])+(k==2?0:(*w)[d]);int q=k==0?i:k==1?j:d;if(pass)H[q]+=p8(1+(b[q]-x)*ie);else b[q]=std::min(b[q],x);}}
  if(eps>0)for(int r=0;r<T;r++)b[r]-=eps*fl(H[r]);o=b;}
static void cliqueUp(Clu&c,int i,float eps){Clq&q=c.Q[i];const M2*t[3];for(int k=0;k<3;k++)t[k]=q.ht[k]?q.t[k].get():nullptr;
  if(q.s==2)two(&q.h[0],&q.h[1],t[0],nullptr,2,q.mu2,nullptr,eps);
  else if(q.s==3){Pot P{{&q.h[0],&q.h[1],&q.h[2]},{t[0],t[1],t[2]},nullptr};marg2(P,3,*q.mu3,eps);}}
static inline void addm(M2&x,const M2&y,float s){float*a=&x.a[0][0];const float*b=&y.a[0][0];for(int i=0;i<T*T;i++)a[i]+=s*b[i];}
static double up(Clu&c,float eps,Work&W){double root=0;
  for(auto&q:c.Q){for(int j=0;j<q.s;j++){memset(&q.h[j],0,sizeof(V));for(int m:q.m[j])addto(q.h[j],c.fwd[m]?c.m[m]:rv(c.m[m]));for(int k:q.cp[j])addto(q.h[j],c.Q[k].mu2);}
    for(int k=0;k<3;k++)if(q.ht[k]){if(!q.t[k])q.t[k]=W.get();memset(q.t[k].get(),0,sizeof(M2));for(int x:q.ct[k])addm(*q.t[k],*c.Q[x].mu3,1);}
    if(q.s==3&&!q.mu3)q.mu3=W.get();
    if(q.s==1)root+=mn(q.h[0]);else if(q.s>=2)cliqueUp(c,&q-&c.Q[0],eps);}
  return root;}
static void release(Clu&c,Work&W){for(auto&q:c.Q){W.put(q.mu3);for(auto&t:q.t)W.put(t);}}
// edge(j,out): update message j given outside function in edge orientation; returns delta in edge orientation
template<class F>static void down(Clu&c,int i,const V*w2,const M2*w3,float eps,Work&W,F&edge){Clq&q=c.Q[i];
  for(int j=0;j<q.s;j++){if(q.m[j].empty()&&q.cp[j].empty())continue;V o;const M2*t[3];for(int k=0;k<3;k++)t[k]=q.ht[k]?q.t[k].get():nullptr;
    if(q.s==1)memset(&o,0,sizeof o);else if(q.s==2)two(&q.h[0],&q.h[1],t[0],w2,j,o,nullptr,eps);
    else{Pot P{{&q.h[0],&q.h[1],&q.h[2]},{t[0],t[1],t[2]},w3};P.h[j]=nullptr;marg1(P,j,o,eps);}
    for(int m:q.m[j]){V O=o;addto(O,q.h[j]);bool f=c.fwd[m];if(!f)O=rv(O);sub(O,c.m[m]);V d=edge(m,O);addto(q.h[j],f?d:rv(d));}
    for(int x:q.cp[j]){Clq&k=c.Q[x];sub(q.h[j],k.mu2);V ww=o;addto(ww,q.h[j]);down(c,x,&ww,nullptr,eps,W,edge);cliqueUp(c,x,eps);addto(q.h[j],k.mu2);}}
  for(int k=0;k<3;k++)if(q.ht[k]){auto O=W.get();if(q.s==2)two(&q.h[0],&q.h[1],nullptr,w2,3,q.mu2,O.get(),eps);
    else{Pot P{{&q.h[0],&q.h[1],&q.h[2]},{q.ht[0]?q.t[0].get():nullptr,q.ht[1]?q.t[1].get():nullptr,q.ht[2]?q.t[2].get():nullptr},w3};P.t[k]=nullptr;marg2(P,k,*O,eps);}
    for(int x:q.ct[k]){Clq&y=c.Q[x];addm(*q.t[k],*y.mu3,-1);auto ww=W.get();*ww=*O;addm(*ww,*q.t[k],1);down(c,x,nullptr,ww.get(),eps,W,edge);W.put(ww);cliqueUp(c,x,eps);addm(*q.t[k],*y.mu3,1);}W.put(O);}}
