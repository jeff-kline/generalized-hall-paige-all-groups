#include "compact.h"
L ruv(){
 auto h=evalword("Ru",4);mt19937 rng(12);
 T e=id(4060),x=e;L gen,all{e};unordered_map<T,int,Hash> tab;tab[e]=0;
 auto include=[&](T a){
 if(tab.count(a))return;gen.push_back(a);
 for(int i=0;i<all.size();i++)for(auto&g:gen){T y=all[i]*g;if(tab.emplace(y,all.size()).second){all.push_back(std::move(y));assert(all.size()<=2048);}}
 };
 for(int i=0;i<120;i++){x=x*h[rng()%2];int n=1;T a=x;while(a!=e&&n<200){a=a*x;n++;}
 if(n!=12&&n!=14&&n!=16&&n!=8&&n!=6)continue;
 include(power(x,n==12||n==6?3:n==14?7:4));
 for(int j=0;j<gen.size();j++)for(auto&g:h)include(g*gen[j]*inv(g));
 if(all.size()==2048)break;}
 cerr<<"Ru V="<<all.size()<<" gens="<<gen.size()<<" CPU "<<clock()/double(CLOCKS_PER_SEC)<<endl;
 assert(all.size()==2048);return all;
}
