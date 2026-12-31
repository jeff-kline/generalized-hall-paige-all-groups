#include "work.h"
struct Study:Work{
 int n,N;I O0,mark;L group;I q;map<I,int> ids;vector<array<int,3>> maps;I sig;
 Study():Work(false),n(3510),N(49152),mark(n,-1){
 auto oo=orbitlist(H)[1];ifstream in("fa.out");map<int,int> d;
 for(int t:oo){int i,j;in>>i>>j;assert(in&&i==t);if(!d.count(j)){int k=d.size();O0.push_back(i);d[j]=k;}mark[i]=d[j];}
 for(int i=0;i<N;i++){
 T v=id(n);for(int j=c.ls.size();j-->c.depth;){auto&l=c.ls[j];int k=(i/c.size[j+1])%l.tr.size();if(k)v=l.tr[k]*v;}
 I perm;for(int x:O0)perm.push_back(mark[v[x]]);for(int t:oo)assert(perm[mark[t]]==mark[v[t]]);
 if(!ids.count(perm)){int k=ids.size();ids[perm]=k;sig.push_back((perm[0]+1)%3!=perm[1]);}
 q.push_back(ids.at(perm));group.push_back(std::move(v));
 }
 assert(ids.size()==6);
 }
 void info(){
 for(int t=0;t<orbit.size();t++){
 int i=orbit[t][0];auto f=tree.rep(i);auto b=inv(f);map<pair<int,int>,int> rel;int d=0;
 for(int j=0;j<N;j++){auto&g=group[j];bool ok=true;
 for(int x:O)if(g[f[x]]!=f[x]){ok=false;break;}
 if(!ok)continue;
 I perm;for(int x:O0)perm.push_back(mark[b[g[f[x]]]]);
 rel[{q[j],ids.at(perm)}]++;d++;}
 assert(d==stab[i]);set<pair<int,int>> sign;set<int>A,B;int num=rel.at({0,0});for(auto [a,b]:rel){assert(b==num);sign.insert({sig[a.first],sig[a.second]});A.insert(a.first);B.insert(a.second);}
 cout<<t<<" cells "<<orbit[t].size()<<" s "<<d<<" Vstab "<<num<<" A,B "<<A.size()<<","<<B.size()<<" rel "<<rel.size()<<" sign "<<sign.size()<<" Vcells "<<orbit[t].size()*36/rel.size()<<" Tcells "<<orbit[t].size()*4/sign.size()<<endl;}
 }
};
