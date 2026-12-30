#include "src/exact.hpp"
#include <iostream>
#include <string>
using namespace std;
int main() {
    int tests=0;
    auto test=[&](string a,string b,int d) {
        for(int dir=0;dir<2;++dir){
            strip::Trace trace;
            int r=exact::distance(a,b,trace);
            if(r!=d){cerr<<"fail "<<a.size()<<" "<<b.size()<<" "<<r<<" "<<d<<'\n';exit(1);}
            swap(a,b);
            tests++;
        }
    };
    string a(55000,'A');
    test(a,a,0);
    test(a,"",55000);
    test(a,"C",55000);
    test(a,string(55000,'C'),55000);
    for(int gap:{1,1008,1016,1024,1032,1279,1711,1900,2000,2029,2030,2050,3011,50678,54997}){
        test(a,"C"+string(55000-gap-2,'A')+"C",gap+2);
    }
    string b;
    for(int i=0;i<27500;++i)b+="CG";
    test(b,b.substr(1)+"C",2);
    cout<<"PASS "<<tests<<" directed extreme-length pairs\n";
}
