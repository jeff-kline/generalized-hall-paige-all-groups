#define VERIFY
#include "medium.cpp"
template<int N>struct Model{
 using T=E<N>;using L=vector<T>;
 T e=T::one();L gens;string name;
 Model(string s):name(s){gens={readg<N>(s,1),readg<N>(s,2)};}
 L stab(L gen,int at,int &index){
 vector<T>tr(N);I p(N,-1),Q{at};p[at]=0;tr[at]=e;L out;unordered_map<T,int,Hasher<T>>seen;
 for(int i=0;i<Q.size();i++)for(auto &g:gen){int a=Q[i],b=g.a[a];T u=g*tr[a];
 if(p[b]==-1){p[b]=Q.size();Q.push_back(b);tr[b]=u;}else if(!(tr[b]==u)){
 T h=inverse(tr[b])*u;if(seen.emplace(h,1).second)out.push_back(h);}}
 index=Q.size();return out;}
 L close(L gen,int limit){
 L v{e};unordered_map<T,int,Hasher<T>>seen;seen.emplace(e,1);
 for(int i=0;i<v.size();i++)for(auto &h:gen){T u=h*v[i];if(seen.emplace(u,1).second){v.push_back(u);if(v.size()>limit)return {};}}
 return v;}
 L shorten(L gen,int limit){
 L out;L group{e};unordered_map<T,int,Hasher<T>>seen;seen.emplace(e,1);
 for(auto &g:gen)if(!seen.count(g)){
 out.push_back(g);group=close(out,limit);if(!group.size())return gen;
 for(auto&x:group)seen.emplace(x,1);}
 return out;}
 L simple(){T a=gens[0],b=gens[1];for(int mask:{1,2,3}){
 T d=(mask&1)?a:b;L out;for(int i:{0,1})for(int j:{0,1}){
 T g=(i?d:e)*gens[j]*inverse((i^((mask>>j)&1))?d:e);if(!(g==e))out.push_back(g);}
 // use only a mask supplied for index two, not this routine
 return out;}abort();}
 L kernel(int mask){T d=gens[mask&1?0:1];L out;for(int i:{0,1})for(int j:{0,1}){
 T g=(i?d:e)*gens[j]*inverse((i^((mask>>j)&1))?d:e);if(!(g==e))out.push_back(g);}
 return out;}
};
