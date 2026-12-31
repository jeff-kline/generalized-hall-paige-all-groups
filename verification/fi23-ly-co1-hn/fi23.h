#include "util.h"
struct Action{
 int n=31671,p;L s=readg("F23"),h=evalword("F23",1),g;
 T a,b,c;I ix=I(n,-1),near,far,tree=I(n,-1),via=tree;
 T project(const T&x){
 T r;for(int i:near){assert(ix[x[i]]>=0);r.push_back(ix[x[i]]);}return r;}
 T send(int i){
 T t=id(n);while(i!=p){t=t*s[via[i]];i=tree[i];}return t;}
 Action(){
 auto oo=orbitlist(h);assert(oo.size()==3&&oo[0].size()==1&&oo[1].size()==3510&&oo[2].size()==28160);
 p=oo[0][0];near=oo[1];far=oo[2];
 for(int i=0;i<near.size();i++)ix[near[i]]=i;
 for(auto&x:h)g.push_back(project(x));
 I pts{p};tree[p]=p;
 for(int i=0;i<pts.size();i++)for(int j=0;j<2;j++){
 int u=pts[i],v=s[j][u];if(tree[v]<0){tree[v]=u;via[v]=j;pts.push_back(v);}}
 assert(pts.size()==n);
 mt19937 rng(451);T y=id(n);
 for(int j=0;j<100;j++){y=y*h[rng()%2];int r=order(y);if(r%2)continue;
 T z=power(y,r/2);if(fix(z)==3511){a=z;break;}}
 assert(a.size()==n&&a[p]==p&&order(a)==2&&project(a)==id(3510));
 for(auto&x:h)assert(x*a==a*x);
 auto t=send(near[0]);b=t*a*inv(t);
 t=send(far[0]);c=t*a*inv(t);
 assert(a!=b&&order(a*b)==2&&order(a*c)==3);
 }
};
