#include "chain.h"
struct Model:Table{
 T t,ti,e;int cap;I ix;
 Model(string name,int w):Table(name,name=="J3d2"?50232960:name=="McLd2"?898128000:4030387200ULL,w,name=="Hed2"?7:3,name=="Hed2"?343:w==5?81:243,1){
 e=id(c.n);auto gs=evalword(name,w);
 auto in=[&](T h){for(auto&l:c.layers){int i=l.idx[h[l.b]];if(i<0)return false;h=l.back[i]*h;}return h==e;};
 for(auto &x:v)assert(in(x));
 for(auto &x:gs)if(!in(x))t=x;
 assert(!t.empty()&&in(t*t));ti=inv(t);for(auto&x:v)assert(count(v.begin(),v.end(),t*x*ti));
 T g=t;for(int i=1;i<=100;i++){if(g==e){cerr<<"outer order "<<i<<"\n";break;}g=g*t;}
 ix.assign(rep[0].size(),-1);
 }
 void probe(){
 for(auto&[kv,R]:groups){int size=kv.second,n=R.size();
 if(size==1||size==p)continue;
 for(int i=0;i<n;i++)ix[R[i]]=i;
 L A;for(int a:R)A.push_back(sl.unrank(rep[0][a]));map<int,int> dist;I deg(n);vector<set<int>> graph(n);
 long tot=0;int cnt=0;
 for(int i=0;i<n&&i<5;i++)for(int j=0;j<n&&j<3000;j++){
 set<int> ids;for(auto &h:v){int a=cell[sl.rank([&](int x){return A[i][h[A[j][x]]];})];
 if(ix[a]>=0)ids.insert(ix[a]);}
 if(ids.size()){deg[i]++;for(int a:ids)graph[i].insert(a);}dist[ids.size()]++;cnt++;tot+=ids.size();
 if(n<=10&&i==0){cerr<<" "<<i<<" "<<j<<":";for(int a:ids)cerr<<" "<<a;cerr<<endl;}}
 cerr<<"layer "<<size<<" degree "<<deg[0]<<" reach "<<graph[0].size()<<" n "<<n<<" hits "<<tot<<"/"<<cnt<<" dist";
 for(auto&[x,y]:dist)cerr<<" "<<x<<":"<<y;cerr<<endl;
 for(int a:R)ix[a]=-1;
 }
 }
};
