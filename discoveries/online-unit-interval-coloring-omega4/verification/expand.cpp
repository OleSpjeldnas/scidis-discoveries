// Turn the strategy DAG into a plain preorder stream of dyadic coordinates.
// This is a producer only. The checker tree.cpp needs no strategy data.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using X=long long;
constexpr X unit=1LL<<27;
struct Edge { int i,j,d; };
struct Reply { int ref,offset; };
struct Rule {
    int slot;
    vector<Edge> constraints;
    vector<Reply> replies;
};
vector<Rule> rules;
vector<int> widths;
void load(const string &file){
    ifstream in(file);
    string line;
    while(getline(in,line)){
        bool str=false;int level=0,count=0;
        string groups[3];
        for(char c:line){
            if(c=='"'){str=!str;continue;}
            if(str)continue;
            if(c=='['){if(++level==2)++count;continue;}
            if(c==']'){--level;continue;}
            groups[count]+=c==','?' ':c;
        }
        size_t l=line.find('"');widths.push_back(line.find('"',l+1)-l-1);
        istringstream p(groups[0]),q(groups[1]),r(groups[2]);
        int id,g;
        if(!(p>>id>>g)||id!=rules.size())throw "bad id";
        Rule row{g};
        Edge e;while(q>>e.i>>e.j>>e.d)row.constraints.push_back(e);
        Reply a;while(r>>a.ref>>a.offset)row.replies.push_back(a);
        rules.push_back(row);
    }
    if(rules.empty())throw "missing proof";
}
struct Point { X x; int color; };
Point history[32];
long long visited=0;
// b includes both walls. Only the actual history is consulted for legality.
void play(int id,const Point *b,int n,int depth,int used){
    assert(0<=id&&id<rules.size()&&depth<27&&n<=12);
    const auto &row=rules[id];
    int g=row.slot;
    Point a[16];int names[6]={},distinct=0;
    for(int i=0;i<n+2;++i){
        a[i+(i>=g)]=b[i];
        if(i>0&&i<=n){
            int c=b[i].color;if(!names[c])names[c]=++distinct;
        }
    }
    X lo=max(a[g-1].x,a[0].x+unit),hi=min(a[g+1].x,a[n+2].x-unit);
    if(g>=4)lo=max(lo,a[g-4].x+unit);
    if(g+4<=n+2)hi=min(hi,a[g+4].x-unit);
    for(auto [j,k]:row.replies){
        if(j<0){
            lo=max(lo,a[k].x-unit);
            hi=min(hi,a[k].x+unit);
        }else for(auto [p,q,d]:rules[j].constraints){
            if(k+p==g)lo=max(lo,a[k+q].x-unit*d);
            if(k+q==g)hi=min(hi,a[k+p].x+unit*d);
        }
    }
    X x=(lo+hi)/2;
    assert(lo<x&&x<hi);
    printf("%lld\n",x);
    ++visited;
    bool blocked[6]={};
    for(int i=0;i<depth;++i)
        if(abs(history[i].x-x)<=unit)blocked[history[i].color]=true;
    for(int c=0;c<min(6,used+1);++c)if(!blocked[c]){
        auto [j,k]=row.replies.at(names[c]?names[c]-1:distinct);
        assert(0<=j&&j<id);
        a[g]=history[depth]={x,c};
        // Determine the new window width from its stored word length.
        play(j,a+k,widths.at(j),depth+1,max(used,c+1));
    }
}
int main(int argc,char **argv){
    if(argc!=2)return 1;
    load(argv[1]);
    Point wall[2]={{0,-1},{15*unit,-1}};
    play(rules.size()-1,wall,0,0,0);
    cerr<<"wrote "<<visited<<" integer starts with unit "<<unit<<endl;
}
