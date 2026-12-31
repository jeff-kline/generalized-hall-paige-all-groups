#include "hna.h"
struct VC:Letters{
 static int tri(int a,int b,int c){return (a*12+b)*12+c;}
 static int quad(int a,int b,int c,int d){return 12*tri(a,b,c)+d;} static int five(int a,int b,int c,int d,int e){return 12*quad(a,b,c,d)+e;} int idx(const I&v){return five(v[0],v[1],v[2],v[3],v[4]);} W e4,e5;
 I QQ,ii=I(248832,-1),lo=I(N,-1),par=I(N,-1),st=I(N,-1);
 vector<W> rep;vector<int>stab;map<int,I>by;L ranks;
 int o;W a3,t2,out; L vg;
 W down(int u){W s;while(par[u]!=u){s+=48+ig[st[u]];u=par[u];}return s;}
 string add(I v){int i=G.size();ig.push_back(i+1);ig.push_back(i);G.push_back(v);G.push_back(inv(v));return string(1,48+i);}
 int rank(const W&w){
 int t=act(p,G,w),i=lo[t];auto a=applyw(names,G,w);
 while(par[t]!=t){auto&g=G[ig[st[t]]];for(auto&u:a)u=g[u];t=par[t];}
 auto u=decode(pull(a,t));if(ranks[i].empty())return -2-95040*i-ii[idx(u)];return ranks[i][ii[idx(u)]];}
 VC(bool ext=true){
 for(int a=0;a<12;a++)for(int b=0;b<12;b++)if(a!=b)for(int c=0;c<12;c++)if(a!=c&&b!=c)for(int d=0;d<12;d++)if(a!=d&&b!=d&&c!=d)for(int e=0;e<12;e++)if(a!=e&&b!=e&&c!=e&&d!=e){int t=five(a,b,c,d,e);ii[t]=QQ.size();QQ.push_back(t);}
 assert(QQ.size()==95040&&QQ[0]==idx(id(12)));
 for(int j=0;j<2;j++)add(h[j]);
 auto act3=[&](const I&v,int i){int u=QQ[i];return ii[five(v[u/20736],v[u/1728%12],v[u/144%12],v[u/12%12],v[u%12])];};
 L small{sm[0],sm[0],sm[1],inv(sm[1])};vector<W> z(95040);I q{0},seen(95040);seen[0]=1;vector<pair<W,I>> ss;L val(95040);val[0]=id(12);
 for(int i=0;i<q.size();i++)for(int j:{0,2,3}){
 int k=q[i],u=act3(small[j],k);auto w=z[k]+char(48+3+j);I d=val[k]*small[j];
 if(!seen[u]){seen[u]=1;z[u]=w;val[u]=d;q.push_back(u);}else if(d!=val[u])ss.push_back({w+rev(z[u]),d*inv(val[u])});}
 assert(q.size()==95040);
 int left=qqq(ss);
 assert(left==2520);
 a3=z[ii[five(1,2,0,3,4)]];t2=z[ii[five(1,0,2,3,4)]];
 e4=z[ii[five(0,1,3,2,4)]];e5=z[ii[five(0,1,2,4,3)]];if(ext){
 W w="0201010101020202010201020201";I u=applyw(id(),G,rev(w)+"1"+w);
 auto t=orb(inside({G[0],u}));assert(t[0].size()==1);
 I f=outer(G,u,p,t[0][0]);I b=applyw(f,G,rev(trans(f[p])));I d=decode(names*b);assert(sign(d)==1);
 I r=applyw(b,G,rev(z[ii[idx(d)]]));assert(r[p]==p&&idx(decode(names*r))==QQ[0]);
 out=add(r);
 }
 mt19937 rng(317);
 for(int t=0;t<N;t++)if(lo[t]<0){
 int i=ranks.size();ranks.emplace_back(95040,-1);auto &rk=ranks.back();I v{t};lo[t]=i;par[t]=t;
 for(int j=0;j<v.size();j++)for(int k=7;k<11;k++){int b=G[k][v[j]];if(lo[b]<0){lo[b]=i;par[b]=v[j];st[b]=k;v.push_back(b);}else assert(lo[b]==i);}
 if(v.size()==2520){rk.clear();rk.shrink_to_fit();continue;}int s=2520/v.size();assert(v.size()*s==2520);
 W tau=trans(t);L sub{id(12)},gens;set<I> grp{sub[0]};
 int iter=0;while(sub.size()<s){
 int a=v[rng()%v.size()],k=7+rng()%4;W w=tau+rev(down(a))+char(48+k)+down(G[k][a])+rev(tau);
 auto b=decode(applyw(names,G,w));assert(++iter<5000);if(grp.count(b))continue;
 gens.push_back(b);for(int l=0;l<sub.size();l++)for(auto&d:gens){I u=sub[l]*d;if(grp.insert(u).second)sub.push_back(u);}}
 assert(sub.size()==s);
 for(int a=0;a<95040;a++)if(rk[a]==-1){I y{a};int m=rep.size();rk[a]=m;for(int j=0;j<y.size();j++)for(auto&d:gens){int b=act3(d,y[j]);if(rk[b]==-1)rk[b]=m,y.push_back(b);else assert(rk[b]==m);}
 assert(s%y.size()==0);if(s==y.size()){for(int j:y)rk[j]=-2-95040*i-a;continue;}by[s/y.size()].push_back(m);stab.push_back(s/y.size());rep.push_back(z[a]+tau);}
 }
 for(int i=0;i<rep.size();i+=81)assert(rank(rep[i])==i);
 o=rank("");
 }
 int qqq(const vector<pair<W,I>>&ss){
 mt19937 rng(651);for(int z=0;z<100;z++){auto [s,a]=ss[rng()%ss.size()];auto [t,b]=ss[rng()%ss.size()];L v{id(12)};set<I> k{v[0]};
 for(int j=0;j<v.size();j++)for(auto d:{&a,&b}){auto y=v[j]* *d;if(k.insert(y).second)v.push_back(y);}
 if(v.size()!=2520)continue;
 vg={a,b};for(auto w:{s,t}){auto r=applyw(id(),G,w);assert(idx(decode(names*r))==QQ[0]);add(r);}return v.size();}
 return 0;}
};
