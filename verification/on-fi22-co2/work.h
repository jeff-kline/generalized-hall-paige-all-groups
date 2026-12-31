#include "tree.h"
struct Work:Geometry{
 vector<array<int,6>> a;
 vector<I> orbit;I cl;
 Work(bool flag):Geometry(flag),cl(stab.size(),-1){
 for(int i=0;i<stab.size();i++){
 auto x=tree.rep(i);assert(tree.get([&](int b){return x[b];})==i);
 array<int,6> v{};for(int j=0;j<O.size();j++)v[j]=x[O[j]];a.push_back(v);}
 for(int i=0;i<stab.size();i++)if(cl[i]<0){
 int k=orbit.size();I s{i};cl[i]=k;
 for(int t=0;t<s.size();t++)for(auto&h:H)for(int side:{0,1}){
 int j=tree.get([&](int b){int l=find(O.begin(),O.end(),side?h[b]:b)-O.begin();assert(l<O.size());int u=a[s[t]][l];return side?u:h[u];});
 assert(stab[i]==stab[j]);if(cl[j]<0){cl[j]=k;s.push_back(j);}else assert(cl[j]==k);}
 orbit.push_back(s);}
 }
 int pt(int j,int d){int u=0;for(int i=c.depth;i<c.ls.size();i++){auto&l=c.ls[i];int k=j/(c.size[i+1]);j%=c.size[i+1];if(k)u++;}
 for(int i=c.ls.size();i-->c.depth;){auto&l=c.ls[i];int k=seq[i];if(k)d=l.tr[k][d];}return d;}
 I seq=I(20);
 int eval(int j,int d){for(int i=c.ls.size();i-->c.depth;){auto&l=c.ls[i];int k=(j/c.size[i+1])%l.tr.size();if(k)d=l.tr[k][d];}return d;}
};
