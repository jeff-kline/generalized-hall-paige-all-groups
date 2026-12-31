#include "free5.h"
struct Max: VC{
 I loh=I(N,-1),ph=I(N,-1),sh=I(N,-1),ng;L ar;
 vector<W> wh;vector<int> ss,bg,iv,ot;map<pair<int,int>,I>group;
 I ind=I(4096,-1),masks;
 int subset(I v){int k=0;for(int i=0;i<5;i++)k|=1<<v[i];return k;}
 W drop(int x){W s;while(ph[x]!=x){s+=48+ig[sh[x]];x=ph[x];}return s;}
 int rk(const W&w){int t=act(p,G,w),i=loh[t];I a=applyw(names,G,w);
 while(ph[t]!=t){auto&g=G[ig[sh[t]]];for(auto&u:a)u=g[u];t=ph[t];}
 return ar[i][ind[subset(decode(pull(a,t)))]];}
 Max(){
 for(auto&g:{a3,t2,e4,e5})ng.push_back(add(applyw(id(),G,g))[0]-48);
 I gen{7,8,9,10};for(auto a:ng)gen.push_back(a);
 vector<W> z;I q{31};masks=q;z.push_back("");ind[31]=0;
 for(int j=0;j<q.size();j++)for(int k:{3,5,6}){int a=k==3?0:1;auto v=k==6?inv(sm[1]):sm[a];int u=0;for(int b=0;b<12;b++)if(q[j]>>b&1)u|=1<<v[b];if(ind[u]<0){ind[u]=q.size();q.push_back(u);z.push_back(z[j]+char(k+48));}}
 masks=q;assert(q.size()==792);
 mt19937 rng(437);
 for(int t=0;t<N;t++)if(loh[t]<0){
 int i=ar.size();ar.emplace_back(792,-1);auto&rt=ar.back();I v{t};loh[t]=i;ph[t]=t;
 for(int j=0;j<v.size();j++)for(int k:gen){int b=G[k][v[j]];if(loh[b]<0){loh[b]=i;ph[b]=v[j];sh[b]=k;v.push_back(b);}else assert(loh[b]==i);}
 int s=302400/v.size();assert(s*v.size()==302400);
 W tau=trans(t);L sub{id(12)},gens;set<I> grp{sub[0]};
 int iter=0;while(sub.size()<s){
 int a=v[rng()%v.size()],k=gen[rng()%gen.size()];W w=tau+rev(drop(a))+char(48+k)+drop(G[k][a])+rev(tau);
 auto b=decode(applyw(names,G,w));assert(++iter<2000);if(grp.count(b))continue;
 gens.push_back(b);for(int l=0;l<sub.size();l++)for(auto&d:gens){I u=sub[l]*d;if(grp.insert(u).second)sub.push_back(u);}}
 assert(sub.size()==s);
 for(int a=0;a<792;a++)if(rt[a]<0){I y{a};int m=wh.size();rt[a]=m;for(int j=0;j<y.size();j++)for(auto&d:gens){
 int bits=0;for(int k=0;k<12;k++)if(masks[y[j]]>>k&1)bits|=1<<d[k];int b=ind[bits];if(rt[b]<0)rt[b]=m,y.push_back(b);else assert(rt[b]==m);}
 assert(s%y.size()==0);wh.push_back(z[a]+tau);
 int r=rank(wh.back()),f=r<0?1:stab[r],b=s/y.size();
 assert(b%f==0&&14400%(b/f)==0);ss.push_back(f);bg.push_back(b);group[{f,b}].push_back(m);}
 }
 for(int i=0;i<wh.size();i++){auto&w=wh[i];assert(rk(w)==i);iv.push_back(rk(rev(w)));ot.push_back(rk(out+w+rev(out)));}
 }
};
