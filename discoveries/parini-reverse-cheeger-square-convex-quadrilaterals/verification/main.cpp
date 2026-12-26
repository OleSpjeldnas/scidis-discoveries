// Adaptive cover of the root box.  theorem.md, sec. 8.   usage: verify [threads [stride offset [nodecap]]]
#include "square.h"
#include <thread>
#include <atomic>
#include <mutex>
#include <memory>
#include <chrono>
#include <ctime>
enum{DOM,THIN,SQUARE,COLL,SLICE,FE6,FE8,FE10,FE12,NK};static const char*KN[NK]={"dom","thin","square","collapse","slice","fe6","fe8","fe10","fe12"};
static const D D0=.025;static long CAP=4000000;
struct Res{long n[NK];long nodes;bool fail;Box bad;D tm[3];};
static D rel(const Box&b,D*r){D S=std::max(b.lo[3],b.hi[3]/2),L=std::max(S,std::fabs(b.lo[2]+b.hi[2])/2);D w[4]={1.5,1.5,1/std::max(std::min(L,1.5),.05),1/b.hi[3]};D m=0;for(int k=0;k<4;k++){r[k]=(b.hi[k]-b.lo[k])*w[k];m=std::max(m,r[k]);}return m;}
static int amax(const D*r){int j=0;for(int k=1;k<4;k++)if(r[k]>r[j])j=k;return j;}
static bool sqbox(const Box&b){return b.lo[0]>=.5-D0&&b.hi[0]<=.5+D0&&b.lo[1]>=.5-D0&&b.hi[1]<=.5+D0&&b.lo[2]>=-D0&&b.hi[2]<=D0&&b.lo[3]>=1-D0&&b.hi[3]<=1+D0;}
static void split(const Box&b,int k,Box&x,Box&y){D m=.5*(b.lo[k]+b.hi[k]);x=y=b;x.hi[k]=m;y.lo[k]=m;}
// returns leaf kind or -1-k (split coordinate k)
static int classify(const Box&b,const Space*const*sp){const bool tri=b.lo[0]==b.hi[0];D r[4];D R=rel(b,r);if(domcell(b))return DOM;if(thincell(b))return THIN;if(sqbox(b))return SQUARE;if(R>.6)return -1-amax(r);
  Geo G(b);if(!tri&&G.col)return COLL;auto h=hullidx(G);if(slicecell(G,h))return SLICE;if(R>.3)return -1-amax(r);
  for(int v=0;v<16;v++)if(!(G.P[v][1].lo>0&&G.P[v][3].lo>0))return -1-amax(r);
  D lambdaTwo=lam2(G,h),z[4];if(lambdaTwo<1.5*G.qhi)lambdaTwo=std::max(lambdaTwo,lam2s(G,h));for(int k=0;k<4;k++)z[k]=.5*(b.lo[k]+b.hi[k]);Box zb;for(int k=0;k<4;k++)zb.lo[k]=zb.hi[k]=z[k];if(!(Geo(zb).qhi<lambdaTwo*.97))return -1-amax(r);
  std::unique_ptr<FE> f;for(int t=0;t<4;t++){f.reset(new FE(*sp[t],z));if(!f->ok)return -1-amax(r);if(f->test(b,lambdaTwo)>0)return FE6+t;Box c;for(int k=0;k<4;k++){c.lo[k]=z[k]-1e-7;c.hi[k]=z[k]+1e-7;}D m=f->test(c,lambdaTwo);if(m==-1||(m>0&&(m>4*f->res2()||t==3)))break;}
  D best=-1.5;int kb=amax(r);for(int k=0;k<4;k++){if(r[k]<R/4)continue;Box c=b;D d=(b.hi[k]-b.lo[k])/4;c.lo[k]+=d;c.hi[k]-=d;D m=f->test(c,lambdaTwo);if(m>best){best=m;kb=k;}}if(best<=-1)kb=amax(r);return -1-kb;}
static void run(const Box&b0,const Space*const*sp,Res&R){std::vector<Box> st{b0};while(!st.empty()){Box b=st.back();st.pop_back();if(++R.nodes>CAP){R.fail=true;R.bad=b;return;}
    int c=classify(b,sp);if(c>=0){R.n[c]++;continue;}Box x,y;split(b,-1-c,x,y);D r[4];if(rel(b,r)<1e-5){R.fail=true;R.bad=b;return;}st.push_back(x);st.push_back(y);}}
int main(int ac,char**av){int nt=ac>1?atoi(av[1]):8,stride=ac>2?atoi(av[2]):1,off=ac>3?atoi(av[3]):0;if(ac>4)CAP=atol(av[4]);
  Space s6(6),s8(8),s10(10),s12(12);const Space*sp[4]={&s6,&s8,&s10,&s12};
  // root box: x in [1/2,1], f in [0,1/2], dx in [-12.5,12.5], dy in [.04,25] (.04 rounded down);
  // triangles: x=1, f=1/2 (vertex 2 is the midpoint of the side 1-3), dx in [0,12.5]
  std::vector<Box> st{{{.5,0,-12.5,.03999999},{1,.5,12.5,25}},{{1,.5,0,.03999999},{1,.5,12.5,25}}},sub;long pd=0,pt=0;
  while(!st.empty()){Box b=st.back();st.pop_back();if(domcell(b)){pd++;continue;}if(thincell(b)){pt++;continue;}D r[4];if(rel(b,r)<=.3){sub.push_back(b);continue;}Box x,y;split(b,amax(r),x,y);st.push_back(x);st.push_back(y);}
  bool sq=squarecell(D0,stderr);printf("square cell %s\n",sq?"certified":"FAILED");
  std::vector<Res> res(sub.size());for(auto&r:res)r=Res();std::atomic<size_t> nx(off);std::vector<std::thread> th;auto t0=std::chrono::steady_clock::now();
  for(int t=0;t<nt;t++)th.emplace_back([&]{for(size_t i;(i=nx.fetch_add(stride))<sub.size();){timespec u,v;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&u);run(sub[i],sp,res[i]);clock_gettime(CLOCK_THREAD_CPUTIME_ID,&v);
      if(getenv("LOG")){const Res&q=res[i];const Box&b=sub[i];char o[512];int m=snprintf(o,512,"S %zu %ld %d %.2f",i,q.nodes,(int)q.fail,v.tv_sec-u.tv_sec+1e-9*(v.tv_nsec-u.tv_nsec));for(int k=0;k<NK;k++)m+=snprintf(o+m,512-m," %ld",q.n[k]);for(int k=0;k<4;k++)m+=snprintf(o+m,512-m," %.4g:%.4g",b.lo[k],b.hi[k]);snprintf(o+m,512-m,"\n");fputs(o,stderr);}}});for(auto&t:th)t.join();
  long n[NK]={0},nodes=0,done=0;int bad=sq?0:1;for(size_t i=off;i<sub.size();i+=stride){done++;for(int k=0;k<NK;k++)n[k]+=res[i].n[k];nodes+=res[i].nodes;if(res[i].fail&&bad++<20){const Box&b=res[i].bad;fprintf(stderr,"FAIL sub %zu nodes %ld:",i,res[i].nodes);for(int k=0;k<4;k++)fprintf(stderr," [%.6g,%.6g]",b.lo[k],b.hi[k]);fprintf(stderr,"\n");}}
  n[DOM]+=pd;n[THIN]+=pt;printf("subroots %ld of %zu\n",done,sub.size());long tot=0;for(int k=0;k<NK;k++){printf("%s %ld\n",KN[k],n[k]);tot+=n[k];}printf("leaves %ld nodes %ld\n%s\n",tot,nodes,bad?"INCOMPLETE":"ALL LEAVES CERTIFIED");
  fprintf(stderr,"failed %d, %.1f s cpu, %.1f s wall\n",bad,clock()/(D)CLOCKS_PER_SEC,std::chrono::duration<D>(std::chrono::steady_clock::now()-t0).count());return bad?1:0;}
