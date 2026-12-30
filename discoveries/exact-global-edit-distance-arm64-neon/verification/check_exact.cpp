#include "oracle.hpp"
#include "exact.hpp"
#include <string>
#include <random>
#include <iostream>
#include <numeric>
using namespace std;
using strip::Trace;
using strip::S;
mt19937 rng(614709);
long long cases,tests,points;
int ri(unsigned n){return rng()%n;}
string random_string(int n,int alphabet=4){
    string s(n,'A');for(auto& c:s)c="ACGT"[ri(alphabet)];
    return s;
}
void fail(S a,S b,int d,int k,int got,string reason){
    cerr<<reason<<" n="<<a.size()<<" m="<<b.size()<<" d="<<d<<" k="<<k<<" got="<<got<<"\n"<<a<<"\n"<<b<<"\n";
    exit(1);
}
// Scalar suffix recurrence over the full unpruned matrix. Directly test admissibility.
int reference(S a,S b) {
    int n=a.size(),m=b.size();
    hint::Hint h(a,b,max(n,m),768,true);
    vector<int> row(m+1);
    for(int j=m;j>=0;j--)row[j]=m-j;
    for(int i=n-1;i>=0;i--){
        int diag=row[m]++;
        for(int j=m-1;j>=0;j--){
            int ans=min(min(row[j],row[j+1])+1,diag+int(a[i]!=b[j]));
            diag=row[j];row[j]=ans;
        }
        if(i%768==0)for(int j=max(0,i+h.lo);j<=min(m,i+h.hi);++j){
            int l=h.suffix(i/768,j-i);
            if(l>row[j]) fail(a.substr(i),b.substr(j),row[j],max(n,m),l,"lower");
            ++points;
        }
    }
    return row[0];
}
void check(S a,S b,bool more){
    ++cases;
    int d=reference(a,b);
    int full=full_matrix(a,b);
    if(full!=d)fail(a,b,d,d,full,"full_matrix");
    int u=upper::chain(a,b);
    if(u<d)fail(a,b,d,u,u,"upper");
    Trace t;
    int upper_strip=bits::bounded<4,0,true>(a,b,max(a.size(),b.size()),t);
    if(upper_strip<d)fail(a,b,d,u,upper_strip,"sloped");
    int r=exact::distance(a,b,t);
    if(r!=d)fail(a,b,d,d,r,"mix");
    S x=a,y=b;strip::trim(x,y);
    for(int k:{d-1,d,d+1,u,int(max(a.size(),b.size())),ri(d+1)}){
        if(k<0)continue;
        auto same=[&](int v,string label){
            if(v!=(d<=k?d:-1))fail(a,b,d,k,v,label);
            ++tests;
        };
        same(bits::bounded<12,2>(a,b,k,t),"guide");
        same(bits::bounded<12,1>(a,b,k,t),"gap");
        same(bits::bounded<12,0>(a,b,k,t),"fixed");
        if(more)same(bits::bounded<4,0>(a,b,k,t),"bridge");
        if(!x.empty()&&!y.empty() && (k<=1800||more))
            same(bi::solve(x,y,k,t),"bi");
    }
}
string binary(unsigned n) {
    string s;
    for(;n>1;n/=2)s+="AC"[n%2];
    return s;
}
int main(int argc,char** argv) {
    int size=argc>1?atoi(argv[1]):5;
    for(int i=1;i<(1<<(size+1));i++)
        for(int j=1;j<(1<<(size+1));j++)
            check(binary(i),binary(j),true);
    for(int n:{1,2,7,8,9,31,63,64,65,127,128,129,255,256,257,510,511,512,513,514,1023,1024,1025,1535,1536,1537,2049}){
        check(string(n,'A'),string(n,'C'),true);
        check(string(n,'A'),string(n+1,'A'),true);
        check(random_string(n),random_string(1),true);
        check(random_string(1),random_string(n),true);
        check(random_string(n),random_string(n+ri(12)),true);
    }
    for(int i=0;i<(argc>2?atoi(argv[2]):600);i++){
        int n=ri(1800)+1;
        int alpha=1+ri(4);
        string a=random_string(n,alpha),b;
        if(i%4==0)b=random_string(ri(1800),alpha);
        else if(i%4==1)b=a.substr(ri(n/2+1))+random_string(ri(n/3+1),alpha);
        else {
            int rate=ri(45);
            for(auto c:a){
                if(ri(100)<rate)b+=random_string(ri(3));
                else b+=c;
            }
        }
        check(a,b,false);
    }
    cout<<"PASS cases="<<cases<<" threshold_tests="<<tests<<" admissibility_points="<<points<<'\n';
}
