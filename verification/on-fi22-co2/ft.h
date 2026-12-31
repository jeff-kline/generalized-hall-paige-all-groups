#pragma once
#include "study.h"
struct FT:Study{
 T t,d;I idx,bit,kind,shift,mode;L reps;I cid;map<int,I>layers;I flip;
 int sign(int i,int j){assert(mark[i]>=0&&mark[j]>=0&&mark[i]!=mark[j]);return (mark[i]+1)%3!=mark[j];}
 int image(int i,int a){return bit[i]?reps[idx[i]][d[a]]:reps[idx[i]][a];}
 int type(int i){return cl[idx[i]];}
 int outer(int i){return find(O.begin(),O.end(),i)-O.begin();}
 template<class F>int locate(F get){
 array<const uint16_t*,32> m;
 int j=tree.locate(get,m);
 int w=kind[cl[j]];
 if(!w)return -1;
 if(w==1)return cid[j];
 auto strip=[&](int x){for(int k=0;k<c.depth;k++)x=m[k][x];return x;};
 int l=sign(reps[j][strip(O0[0])],reps[j][strip(O0[1])]);
 int r=sign(strip(get(O0[0])),strip(get(O0[1])));
 return cid[j]+(l^r);}
 int product(int i,int j,int u){return locate([&](int k){return image(i,group[u][image(j,k)]);});}
 FT(){
 assert(orbit.size()==22);
 for(int i=0;i<N;i++)if(sig[q[i]])d=group[i];else shift.push_back(i);
 assert(shift.size()==24576);
 kind={0,2,1,2,1,2,1,1,1,2,2,1,1,1,2,2,1,1,2,2,1,1};
 mode={0,1,2,3,4,5,6,6,8,9,9,8,12,12,14,15,8,6,5,19,12,2};
 for(int i=0;i<stab.size();i++){
 reps.push_back(tree.rep(i));int j=cl[i];cid.push_back(idx.size());
 for(int k=0;k<kind[j];k++){layers[mode[j]].push_back(idx.size());idx.push_back(i);bit.push_back(k);}
 }
 cerr<<"building outer cpu "<<clock()/1e6<<endl;
 auto gg=readg("F22d2");T e=id(n);
 for(auto&x:gg)if(!c.inside(x)){
 I v=O;sort(v.begin(),v.end());do{
 T y=x;
 for(int j=0;j<6;j++){
 auto&l=c.ls[j];int k=l.idx[y[v[j]]];if(k<0){y.clear();break;}
 y=l.back[k]*y;}
 if(y.empty()||!c.inside(y*y,c.depth))continue;
 bool ok=true;auto liste=orbitlist(H);for(int i:liste[1])if(mark[y[i]]<0)ok=false;
 if(ok&&sign(y[y[O0[0]]],y[y[O0[1]]])==0){t=y;break;}
 }while(next_permutation(v.begin(),v.end()));if(t.size())break;
 }
 assert(!t.empty());
 for(int i:O)assert(outer(t[i])<O.size());for(int u:shift)for(int i:O)assert(group[u][i]==i);
 T b=inv(t);
 for(auto&v0:c.ls[c.depth].sg){auto y=t*v0*b;assert(c.inside(y,c.depth));assert(sign(v0[O0[0]],v0[O0[1]])==sign(y[O0[0]],y[O0[1]]));}
 for(int i=0;i<idx.size();i++){
 assert(locate([&](int k){return image(i,k);})==i);
 int j=locate([&](int k){return t[image(i,b[k])];});assert(j>=0&&mode[type(j)]==mode[type(i)]);
 flip.push_back(j);}
 for(auto&[m,g]:layers){int cnt=0;for(int i:g){assert(flip[flip[i]]==i);cnt+=flip[i]==i;}cerr<<m<<" n="<<g.size()<<" fixed="<<cnt<<endl;}
 cerr<<"done cpu "<<clock()/1e6<<endl;
 }
};
