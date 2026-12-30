// Verify a concrete adversary for six colors on closed unit intervals.
// Input: one left endpoint per node in DFS preorder in units of 0.001.
// Children occur in increasing color order, including one new color if
// available. Their number is computed here from the entire play history.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using namespace std;
using I=int64_t;
constexpr I U=1000;
I start[27],nodes=0,leaves=0,minimum=14*U,maximum=0,full=0,fullLeaves=0;
int color[27],height=0;
void visit(int depth,int used,I multiplicity) {
    I x;
    if(depth>=27 || !(cin>>x) || x<0 || x>14*U)
        throw runtime_error("missing or out of range coordinate, or excessive depth");
    start[depth]=x;
    ++nodes;full+=multiplicity;
    height=max(height,depth+1);
    minimum=min(x,minimum); maximum=max(x,maximum);
    // A clique has common intersection at its largest left endpoint.
    // Only points lying in the new interval can witness a new violation.
    bool forbidden[6]={};
    for(int i=0;i<=depth;++i){
        if(i<depth && (start[i]==x || start[i]+U==x || start[i]==x+U))
            throw runtime_error("endpoint tie");
        if(i<depth && start[i]<=x+U && x<=start[i]+U)forbidden[color[i]]=true;
        I p=start[i];
        if(p<x || p>x+U)continue;
        int overlap=0;
        for(int j=0;j<=depth;++j)
            if(start[j]<=p && p<=start[j]+U)++overlap;
        if(overlap>4)throw runtime_error("clique larger than four");
    }
    bool terminal=true;
    for(int c=0;c<6 && c<=used;++c)if(!forbidden[c]){
        terminal=false;
        color[depth]=c;
        visit(depth+1,max(used,c+1),multiplicity*(c==used?6-used:1));
    }
    if(terminal){ ++leaves;fullLeaves+=multiplicity; }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    try{
        visit(0,0,1);
        cin>>ws;
        if(!cin.eof())throw runtime_error("trailing data");
        cout<<"PASS nodes="<<nodes<<" leaves="<<leaves<<" height="<<height
            <<" expanded_nodes="<<full<<" expanded_leaves="<<fullLeaves
            <<" min="<<minimum<<" max="<<maximum<<" unit="<<U<<"\n";
    }catch(const exception &e){
        cerr<<"FAIL near node "<<nodes<<": "<<e.what()<<"\n";
        return 1;
    }
}
