#include <memory>
#include "th.h"
M tr(const M&x){M y{};for(int i=0;i<N;i++)for(int k=0;k<4;k++){
 U z=x[i][k];while(z){int j=__builtin_ctzll(z);y[k*64+j][i/64]|=U(1)<<(i%64);z&=z-1;}}
 return y;}
int prod(const M&x,const M&y){U t=0;for(int i=0;i<N;i++)for(int j=0;j<4;j++)t^=x[i][j]&y[i][j];return __builtin_parityll(t);}
M take(const M&x,int p){return p==2?x:axis(x);}
M move2(const M&x,const M&y){
 for(int i=0;i<250;i++){
 auto h=walk({a,b});auto z=conj(x,h);int n=order(z*y);if(n%2==0)continue;
 M w=h*pw(z*y,(n+1)/2);assert(conj(x,w)==y);return w;}
 abort();}
struct Base{
 int p;L g;M x,r,transit,cen;unique_ptr<Orb>probe;
 Base(int p):p(p){
 rng.seed(623);g=word(p==3?"5":"3");x=center(g,p);
 for(int j=0;j<500;j++){M y=walk(g);int k=order(y);
 if(p==2){if(k%2)continue;M z=pw(y,k/2);if(x==z)continue;
 probe=make_unique<Orb>(z,g,false,300);if(probe->v.size()==270){r=z;transit=move2(x,r);break;}}
 else if(k==12&&axis(pw(y,4))!=x){
 r=axis(pw(y,4));cen=pw(y,6);probe=make_unique<Orb>(r,g,true,1500);
 if(probe->v.size()==1456&&rk(r^one)==156&&commute(cen,x))break;}
 }
 assert(probe&&probe->v.size()==(p==2?270:1456));cout<<"probe "<<probe->v.size()<<endl;
 }
 void move3(){
 if(p!=3)return;
 auto q=word("3");auto u=center(q,2);auto w=move2(u,cen);L z;for(auto&h:q)z.push_back(conj(h,w));
 unordered_map<M,M,hashM> tab;M t=one;
 for(int i=0;i<5000;i++){
 t=t*z[rng()%2];tab.emplace(axis(conj(x,t)),t);
 auto k=axis(conj(r,t));auto it=tab.find(k);
 if(it!=tab.end()){transit=it->second*inv(t);assert(axis(conj(x,transit))==r);cout<<"transport at "<<i<<endl;return;}}
 cout<<"failure "<<tab.size()<<endl;abort();}
};
