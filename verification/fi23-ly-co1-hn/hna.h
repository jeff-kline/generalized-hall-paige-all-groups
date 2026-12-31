#include "hnp.h"
#include <set>
using W=string;
template<class T>T applyw(T v,const L&g,const W&s){for(auto k:s)for(auto&t:v)t=g[k-48][t];return v;}
int act(int v,const L&g,const W&s){for(auto k:s)v=g[k-48][v];return v;}
struct Letters{
 L G=init(),h=inside(G),sm;
 int p;I y,Ix=I(N,-1),names,mask=I(N),wordmap=I(4096,-1),w;
 I bits;int sel[64];W trans(int q){W s;while(q!=p){s+=char(48+step[q]);q=parent[q];}reverse(s.begin(),s.end());return s;}
 W rev(W s){reverse(s.begin(),s.end());for(char&k:s)k=48+ig[k-48];return s;}
 I parent=I(N,-1),step=I(N,-1),ig{0,2,1};
 Letters(){
 auto t=orb(h);assert(t[0].size()==1&&t[1].size()==462);p=t[0][0];y=t[1];G.push_back(inv(G[1]));
 I v{p};parent[p]=p;for(int i=0;i<v.size();i++)for(int j=0;j<3;j++){
 int b=G[j][v[i]];if(parent[b]<0)parent[b]=v[i],step[b]=j,v.push_back(b);}assert(v.size()==N);
 for(int i=0;i<2048;i++)if(__builtin_popcount(i)==6){wordmap[i]=wordmap[4095-i]=w.size();w.push_back(i);}
 I a{1,0,9,8,7,6,5,4,3,2,11,10};I c=id(12);rotate(c.begin(),c.begin()+1,c.end()-1);sm={a,c};h[1]=h[0]*h[1];
 I pts{y[0]};Ix[y[0]]=50;
 for(int i=0;i<pts.size();i++)for(int j=0;j<2;j++){
 int b=h[j][pts[i]],z=0;for(int l=0;l<12;l++)if(w[Ix[pts[i]]]>>l&1)z|=1<<sm[j][l];int f=wordmap[z];
 if(Ix[b]<0)Ix[b]=f,pts.push_back(b);else assert(Ix[b]==f);}
 assert(pts.size()==462);I seen(462);for(int u:y){assert(!seen[Ix[u]]++);mask[u]=w[Ix[u]];}
 mt19937 rng(5);for(;;){bits=I(12);names.clear();for(int j=0;j<6;j++){int u=y[rng()%462];names.push_back(u);for(int i=0;i<12;i++)if(mask[u]>>i&1)bits[i]|=1<<j;}
 fill(sel,sel+64,-1);for(int i=0;i<12;i++)sel[bits[i]]=i;
 int r=0;for(int j=0;j<64;j++){bool ok=true;for(int i=0;i<12;i++)if(sel[bits[i]^j]<0)ok=false;r+=ok;}
 if(r==1&&set<int>(bits.begin(),bits.end()).size()==12)break;}
 }
 I decode(const I&q){assert(q.size()==6);int b[12]={};
 for(int j=0;j<6;j++){assert(Ix[q[j]]>=0);unsigned t=mask[q[j]];while(t){b[__builtin_ctz(t)]|=1<<j;t&=t-1;}}
 for(int i=0;i<12;i++){int z=b[0]^bits[i];I g(12);bool ok=true;for(int k=0;k<12;k++){int j=sel[b[k]^z];if(j<0){ok=false;break;}g[j]=k;}
 if(ok)return g;}abort();}
 int sign(I v){return (12-orb({v}).size())%2;}
 I pull(I u,int t){while(t!=p){int k=ig[step[t]];for(auto&x:u)x=G[k][x];t=parent[t];}return u;}
};
