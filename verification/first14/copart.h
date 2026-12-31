#include "co.h"
struct CO{
 L v;Chain c;Slots sl;map<int,I>by;L small,proto,D;unordered_map<T,int,Hash> tab;unordered_map<int,int> where;
 CO():v(findco()),c(readg("Co3"),495766656000ULL),sl(c,v){
 int r,n;ifstream in("co.rank");long cnt=0;while(in>>r>>n){by[r].resize(n);for(int&i:by[r]){in>>i;assert(in&&i>=0&&i<sl.n);}cnt+=r*n;}
 assert(cnt==sl.n&&by[1].size()==10&&by[11].size()==130&&by[891].size()==800&&by[2673].size()==69120);
 for(int i=0;i<v.size();i++)tab[v[i]]=i;assert(tab.size()==2673);
 for(int i=0;i<243;i++)for(int j=0;j<243;j++){assert(v[i]*v[j]==v[j]*v[i]);assert(tab.at(v[i]*v[j])<243);}
 }
 int line(const T&x){T y=inv(x);I q;
 for(int i=1;i<243;i++)if(tab.count(x*v[i]*y))q.push_back(i);
 assert(q.size()==2&&v[q.front()]*v[q.back()]==v[0]);return q[0];}
 int act(const T&x,int i){T y=x*v[i]*inv(x);return min(tab.at(y),tab.at(inv(y)));}
 void part(){
 set<int> lines;
 for(int r:{1,11})for(int i:by[r]){
 auto x=sl.unrank(i);for(int j=0;j<243;j++)assert(tab.at(x*v[j]*inv(x))<243);
 for(int j=0;j<2673;j+=243)D.push_back(x*v[j]);}
 assert(D.size()==1540);
 cerr<<"D line probes "<<D.size()<<endl;
 set<int> orb;map<int,T> back;
 for(auto&x:D){int k=act(x,1);orb.insert(k);back[k]=inv(x);}
 assert(orb.size()==55);
 // Complete the left V factors in V x V. U fixes all U lines.
 for(auto&x:D)for(int j=0;j<2673;j+=243)assert(orb.count(act(v[j],act(x,1))));
 assert(orb.count(1));
 cerr<<"full D orbit "<<orb.size()<<endl;
 set<int> vo;map<int,T> fix;
 for(int j=0;j<2673;j+=243){int k=act(v[j],1);vo.insert(k);fix[k]=v[j];}assert(vo.size()==11);
 for(int a:by[891]){
 T x=sl.unrank(a);int s=line(x),t=line(inv(x));assert(orb.count(s)&&orb.count(t));
 for(int z:{s,t}){set<int> q;for(int j=0;j<2673;j+=243)q.insert(act(v[j],z));assert(q.size()==11);}
 if(vo.count(s)&&vo.count(t)){
 T y=inv(fix[t])*x*fix[s];assert(line(y)==1&&line(inv(y))==1);
 int n=proto.size();proto.push_back(y);
 for(auto&h:v){int q=sl.rank([&](int i){return x[h[i]];});auto it=where.emplace(q,n);assert(it.second||it.first->second==n);}
 }}
 assert(proto.size()==32&&where.size()==32*891);
 cerr<<"proto "<<proto.size()<<endl;
 }
 vector<vector<unsigned>> support(){
 vector<vector<unsigned>> M(32,vector<unsigned>(32));
 for(int i=0;i<32;i++)for(int j=0;j<32;j++)for(int a=0;a<243;a++){
 int z=sl.rank([&](int k){return proto[i][v[a][proto[j][k]]];});auto f=where.find(z);if(f!=where.end())M[i][j]|=1u<<f->second;}
 return M;}
};
