#include "square.h"
#include <cstdio>
#include <random>
// Overwrite each certificate input of a passing leaf by NaN (or inf); every altered test must reject.
int main(){Space s(6);std::mt19937 g(1);std::uniform_real_distribution<D> U(0,1);long base=0,t=0,bad=0;D bv[2]={NAN,INFINITY};
 for(int it=0;it<400&&base<12;it++){Box b;D z[4]={.5+.4*U(g),.1+.4*U(g),-.3+.6*U(g),.7+.6*U(g)};for(int k=0;k<4;k++){b.lo[k]=z[k]-1e-4;b.hi[k]=z[k]+1e-4;}
  Geo G(b);auto h=hullidx(G);D lambdaTwo=lam2(G,h);FE f(s,z);if(!f.ok||!(f.test(b,lambdaTwo)>0))continue;base++;
  for(D w:bv){auto chk=[&](const char*n){t++;D m=f.test(b,lambdaTwo);if(m>0){bad++;printf("ACCEPT %s w=%g m=%g\n",n,w,m);}};
   auto tryI=[&](I&x,const char*n0){I o=x;for(int e=0;e<3;e++){char n[40];snprintf(n,40,"%s end%d",n0,e);x=o;if(e!=1)x.hi=w;if(e!=0)x.lo=(w==w&&e==1)?-w:(w==w?-w:w);chk(n);}x=o;};
   auto tryD=[&](D&x,const char*n){D o=x;x=w;chk(n);x=o;};
   for(int i=0;i<2;i++){tryI(f.Ixx[i],"Ixx");tryI(f.n2[i],"n2");tryI(f.ix2[i],"ix2");tryI(f.M[i],"M");tryD(f.c0[i],"c0");for(int j=0;j<4;j++)tryD(f.g[i][j],"g");
    for(int a=0;a<7;a++)for(int c=a;c<7;c++){{char q[20];snprintf(q,20,"Gr%d%d",a,c);tryI(f.Gr[i][a][c],q);};if(a){char q[20];snprintf(q,20,"Sx%d%d",a,c);tryI(f.Sx[i][a][c],q);};}}
   for(int k=0;k<4;k++){tryD(f.z0[k],"z0");tryD(f.p[k],"p");}
   {t++;D m=f.test(b,w==w?-w:w);if(m>0){bad++;printf("ACCEPT lambdaTwo\n");}}
  }}
 long rb=0,rt=0;for(D w:bv)for(int a=0;a<4;a++){D y=1e6;D q[3]={5,20,.01};if(a==0)y=w;else if(a<3)q[a-1]=a==1?-w:w;I d(a==3?w:.01);rt++;D y0=y;if(ric(y,q[0],q[1],d)){printf("ric arg %d w=%g -> y %g (in %g)\n",a,w,y,y0);rb++;}}
 printf("base %ld tests %ld accepted %ld; ric %ld accepted %ld\n",base,t,bad,rt,rb);}
