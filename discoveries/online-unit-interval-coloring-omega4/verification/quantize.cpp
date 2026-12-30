// Preserve every comparison on a play, and forbid all exact endpoint ties.
// Use integer bounds x_j - x_i <= D[i][j]. Variable 0 is the origin.
// Each subtree projects to its ancestors after a single elimination step.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=28, INF=100000000, old=1<<27;
struct Node { int x,children; };
vector<Node> tree;
int a[N],c[N],distances[N][N],scale,width;
vector<int> low;
size_t ptr;
void read(int i,int used){
    int x;
    if(i==N || scanf("%d",&x)!=1)throw runtime_error("bad input");
    int idx=tree.size();
    tree.push_back({x,0});a[i]=x;
    bool ban[6]={};
    for(int j=1;j<i;++j)if(abs(x-a[j])<=old)ban[c[j]]=true;
    for(int k=0;k<=min(5,used);++k)if(!ban[k]){
        ++tree[idx].children;
        c[i]=k;read(i+1,max(k+1,used));
    }
}
bool project(int i,bool save){
    size_t id=ptr++;
    int x=a[i]=tree[id].x;
    auto &D=distances;
    D[i][i]=0; D[i][0]=0;D[0][i]=width;
    for(int j=1;j<i;++j){
        int l=a[j]<x?j:i,r=i+j-l;
        D[l][r]=a[r]-a[l]<=old?scale-1:INF;
        D[r][l]=a[r]-a[l]<=old?-1:-scale-1;
    }
    for(int k=0;k<tree[id].children;++k)if(!project(i+1,save))return false;
    if(save)for(int k=0;k<i;++k)low[id*N+k]=-D[i][k];
    for(int j=0;j<i;++j){
        if(D[j][i]==INF)continue;
        for(int k=0;k<i;++k)if(D[i][k]<INF)
            D[j][k]=min(D[j][k],D[j][i]+D[i][k]);
        if(D[j][j]<0)return false;
    }
    return true;
}
bool test(int u,int w,bool save=false){
    scale=u;width=w;ptr=0;distances[0][0]=0;
    bool ok=project(1,save);
    cerr<<"unit "<<u<<" span "<<w<<" feasible "<<ok<<" processed "<<ptr<<endl;
    return ok;
}
void emit(int i){
    size_t id=ptr++;
    a[i]=0;
    for(int k=0;k<i;++k)a[i]=max(a[i],a[k]+low[id*N+k]);
    printf("%d\n",a[i]);
    for(int k=0;k<tree[id].children;++k)emit(i+1);
}
int main(){
    read(1,0);
    const int u=1000,hi=14000;
    low.resize(tree.size()*N);
    if(!test(u,hi,true))return 1;
    ptr=0;emit(1);
}
