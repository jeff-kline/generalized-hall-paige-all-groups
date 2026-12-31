#pragma once
#include "ft.h"
struct FP:FT{
 vector<I>Lft,Rgt;I src,dst;vector<I> byid;
 FP(){
 L extended=H;extended.push_back(d);for(auto&h:extended){
 I l,r;T b=inv(h);
 for(int i=0;i<idx.size();i++){
 int x=locate([&](int v){return h[image(i,v)];});
 int y=locate([&](int v){return image(i,b[v]);});
 assert(x>=0&&y>=0&&type(x)==type(i)&&type(y)==type(i));l.push_back(x);r.push_back(y);}
 Lft.push_back(l);Rgt.push_back(r);}
 src=classes(Lft);dst=classes(Rgt);
 byid.resize(22);for(int i=0;i<idx.size();i++)byid[type(i)].push_back(i);
 }
 I classes(const vector<I>&A){
 I ix(idx.size(),-1);for(int i=0;i<ix.size();i++)if(ix[i]<0){
 I l{i};ix[i]=i;for(int j=0;j<l.size();j++)for(auto&v:A)if(ix[v[l[j]]]<0){ix[v[l[j]]]=i;l.push_back(v[l[j]]);}}
 return ix;}
 vector<pair<int,int>> identify(int t,int u){
 int x=src[byid[t][0]];set<int> seen;vector<pair<int,int>> good;
 for(int y:byid[u])if(seen.insert(dst[y]).second){
 map<int,int>d;d[x]=dst[y];I l{x};bool ok=true;
 for(int j=0;j<l.size()&&ok;j++)for(int k=0;k<H.size();k++){
 int a=src[Rgt[k][l[j]]],b=dst[Lft[k][d.at(l[j])]];
 if(!d.count(a)){d[a]=b;l.push_back(a);}else if(d.at(a)!=b)ok=false;}
 if(ok)good.push_back({x,dst[y]});}
 return good;}
 void info(){
 for(int t=1;t<22;t++){
 auto&G=byid[t];int x=G[0];set<int> l,r;for(int i:G){l.insert(dst[i]);r.insert(src[i]);}
 auto eq=identify(t,t);cout<<t<<" count "<<G.size()<<" m "<<l.size()<<","<<r.size()<<" b "<<G.size()/l.size()/r.size()<<" maps "<<eq.size()<<" supports ";
 for(auto [X,Y]:eq){
 int a=-1;for(int i:G)if(dst[i]==Y){a=i;break;}
 set<int>f;for(int h:shift){int v=product(x,a,h);if(v>=0&&type(v)==t&&src[v]==src[a]&&dst[v]==dst[x])f.insert(v);}
 cout<<f.size()<<" ";}
 cout<<endl;}
 }
};
