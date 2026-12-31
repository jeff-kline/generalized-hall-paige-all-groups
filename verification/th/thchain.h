#include "thbase.h"
I id(int n){I v(n);iota(v.begin(),v.end(),0);return v;}
I inverse(const I&g){I x(g.size(),-1);for(int j=0;j<g.size();j++){assert(x[g[j]]<0);x[g[j]]=j;}return x;}
I operator*(const I&x,const I&y){I z(x.size());for(int j=0;j<x.size();j++)z[j]=y[x[j]];return z;}
struct BSG{
 int n;U bound;struct T{int b;I which;P acts;vector<string> ws;};
 vector<T> layers;I ord;P gen;L gens;
 M eval(string w){auto t=one;for(char k:w)t=t*gens[k-'0'];return t;}
 BSG(Base&b):n(b.probe->v.size()),bound(b.p==2?92897280/2:25474176/3){
 for(int i=0;i<2;i++){auto y=b.probe->act[i];gen.push_back(y);gen.push_back(inverse(y));gens.push_back(b.g[i]);gens.push_back(inv(b.g[i]));}
 // Build a base from random Schreier elements. Store matrix lifts in each layer.
 auto G=gen;auto g=gens;U h=bound;
 for(int i=0;i<12&&h>1;i++){
 int x=0;while(x<n&&all_of(G.begin(),G.end(),[&](auto&y){return y[x]==x;}))x++;
 assert(x<n);
 I v{x},ix(n,-1);ix[x]=0;P act{id(n)};L mat{one};
 for(int j=0;j<v.size();j++)for(int k=0;k<G.size();k++){
 int u=G[k][v[j]];if(ix[u]<0){ix[u]=v.size();v.push_back(u);act.push_back(act[j]*G[k]);mat.push_back(mat[j]*g[k]);}}
 P ng;L nm;
 for(int j=0;j<120&&ng.size()<12;j++){int a=rng()%v.size(),k=rng()%G.size(),d=ix[G[k][v[a]]];I r=act[a]*G[k]*inverse(act[d]);
 if(r==id(n))continue;
 assert(r[x]==x);ng.push_back(r);nm.push_back(mat[a]*g[k]*inv(mat[d]));}
 cout<<"L "<<x<<" "<<v.size()<<" rem "<<h<<endl;
 assert(h%v.size()==0);h/=v.size();ord.push_back(v.size());layers.push_back({x,ix,std::move(act),{}});lifts.push_back(std::move(mat));
 G=std::move(ng);g=std::move(nm);
 }
 assert(h==1);
 }
 vector<L> lifts;
 M matrix(I code){M g=one;for(int j=code.size()-1;j>=0;j--)g=g*lifts[j][code[j]];return g;}
 I perm(I code){I g=id(n);for(int j=code.size()-1;j>=0;j--)g=g*layers[j].acts[code[j]];return g;}
};
