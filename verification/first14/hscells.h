#include "hs.h"
// V-right coset key, product of labels use conventional g*h
struct HScells:HS{
 using P=E<100>;
 I tr;int pt;L R;vector<I> layers;map<pair<int,int>,I> by;I dc;I bit;int index;
 unordered_map<U,int> rank;
 U key(const T&x)const{T y=inverse(x);int i=0;while(tr[y.a[i]]<0)i++;auto &h=v[tr[y.a[i]]];
 U k=0;for(int j=0;j<9;j++)k=k*100+h.a[y.a[j]];return k;}
 int cell(const T&x)const{return dc[rank.at(key(x))];}
 HScells(L input={},bool outer=true){
 if(!input.empty())v=input;
 int p=v.size();L vg=shorten(v,p);tr.assign(100,-1);
 pt=-1;for(int j=0;j<100;j++){set<int>hit;for(auto &x:v)hit.insert(x.a[j]);if(hit.size()==p){pt=j;break;}}
 assert(pt!=-1);for(int i=0;i<p;i++)tr[inverse(v[i]).a[pt]]=i;
 index=44352000/p;int total=index*(1+outer);
 rank.reserve(total);L q;q.reserve(total);q.push_back(e);rank.emplace(key(e),0);bit.push_back(0);
 L gs{a,b};if(outer)gs.push_back(c);
 for(int i=0;i<q.size();i++)for(int u=0;u<gs.size();u++){
 T y=gs[u]*q[i];int t=bit[i]^(u==2);auto k=rank.emplace(key(y),q.size());if(k.second){q.push_back(y);bit.push_back(t);}
 else assert(bit[k.first->second]==t);}
 cerr<<"order "<<p<<" cosets "<<q.size()<<" expected "<<total<<endl;assert(q.size()==total);
 dc.assign(total,-1);for(int i=0;i<total;i++)if(dc[i]<0){
 int j=R.size();R.push_back(q[i]);I W{i};dc[i]=j;
 for(int k=0;k<W.size();k++)for(auto &x:vg){int l=rank.at(key(x*q[W[k]]));if(dc[l]<0){dc[l]=j;W.push_back(l);}else assert(dc[l]==j);}
 by[{bit[i],W.size()}].push_back(j);}
 for(auto &it:by)cerr<<" "<<it.first.first<<"/"<<it.first.second<<":"<<it.second.size();cerr<<endl;}
};
