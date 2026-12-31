#include "cfast.h"
struct CP:Fast{
 vector<I>Lft,Rgt;I src,dst;
 int type(int i){return label[i][0];}
 I classes(const vector<I>&A){
 I ix(label.size(),-1);for(int i=0;i<ix.size();i++)if(ix[i]<0){
 I l{i};ix[i]=i;for(int j=0;j<l.size();j++)for(auto&v:A)if(ix[v[l[j]]]<0){ix[v[l[j]]]=i;l.push_back(v[l[j]]);}}
 return ix;}
 CP(){
 for(auto&h:H){
 I l,r;int t=k(h);
 for(auto [b,i,a]:label){l.push_back(record[b][720*m(t,i)+a]);r.push_back(record[b][720*i+m(a,invK[t])]);}
 Lft.push_back(l);Rgt.push_back(r);}
 src=classes(Lft);dst=classes(Rgt);
 }
};
