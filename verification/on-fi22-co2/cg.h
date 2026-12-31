#pragma once
#include "work.h"
struct CGeo:Work{
 L V,K,normal,rep;vector<I> blocks;I index=I(2300,-1);I points,offset,ind,Ulist,invK,UL,UR;
 map<T,int> kid;vector<I> mul;vector<vector<pair<int,int>>> rel;
 T key(const T&h){
 T z;for(auto&b:blocks)z.push_back(index[h[b[0]]]);return z;}
 int k(const T&h){return kid.at(key(h));}
 int m(int i,int j){return mul[i][j];}
 CGeo():Work(true){
 V=pcore("Co2",8,2,16384);assert(V.size()==16384);
 blocks=orbitlist(V);for(int i=0;i<blocks.size();i++)for(int a:blocks[i])index[a]=i;
 cerr<<"blocks "<<blocks.size()<<endl;
 K.push_back(id(2300));kid[key(K[0])]=0;for(int i=0;i<K.size();i++)for(auto&h:H){T y=h*K[i];if(kid.emplace(key(y),K.size()).second)K.push_back(y);}
 cerr<<"K "<<K.size()<<endl;
 assert(K.size()==720);
 for(auto&x:K){auto a=key(x);I row;for(auto&y:K)row.push_back(kid.at(a*key(y)));mul.push_back(row);invK.push_back(k(inv(x)));}

 for(int i=0;i<stab.size();i++)rep.push_back(tree.rep(i));
 cerr<<"prepared "<<clock()/1e6<<endl;
 }
 T full(int j){
 T x=id(2300);for(int i=c.ls.size();i-->c.depth;){auto&l=c.ls[i];int k=(j/c.size[i+1])%l.tr.size();if(k)x=l.tr[k]*x;}return x;}
};
