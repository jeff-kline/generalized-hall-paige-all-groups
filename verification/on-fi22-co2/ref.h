#pragma once
#include "pair.h"
struct Ref:Pairs{
 using Key=array<int,3>;
 int N=8232;I mulidx=I(n,-1),in,mod,te,V,tmp,cos,conj; L wds,cm,base; vector<L> fix;
 I t=w[0],ti=inv(t);
 int act(int i,int j){return H.at(wds[i],j);}
 int m(int i,int j){return mulidx[act(i,tmp[j])];}
 int a(int i,int j){return cm[i][j];}
 Ref(){
 assert(t[p]==q&&t[q]==p);
 for(int i:z.sets.at(z.idx[r])){mulidx[i]=tmp.size();tmp.push_back(i);wds.push_back(hp[i]);}
 assert(tmp.size()==N&&tmp[0]==r);
 for(int i=0;i<N;i++){
  in.push_back(mulidx[H.back(wds[i],r)]);assert(m(i,in.back())==0);
  int j=i;for(int k=0;k<7;k++)j=m(j,i);
  if(j==i) V.push_back(i);
  conj.push_back(mulidx[t[act(i,ti[r])]]);
 }
 cerr<<"V "<<V.size()<<endl;
 assert(V.size()==343);for(int u:V)for(int v:V)assert(binary_search(V.begin(),V.end(),m(u,v)));mod.assign(N,-1);
 for(int i=0;i<N;i++)if(mod[i]<0){
  for(int j:V){int k=m(i,j);assert(mod[k]<0);mod[k]=cos.size();}
  cos.push_back(i);}
 assert(cos.size()==24);
 for(int i:V)assert(mod[i]==0&&mod[conj[i]]==0);
 for(int i:cos){I row;for(int j:cos)row.push_back(mod[m(i,j)]);cm.push_back(row);
  for(int v:V)assert(!mod[m(m(i,v),in[i])]);}
 for(int k=0;k<rep.size();k++)if(mass[k]!=N){
  int xp=S.at(rep[k],p),xq=S.at(rep[k],q);L f;
  for(int i=0;i<N;i++)if(act(i,xp)==xp&&act(i,xq)==xq){
   int b=mulidx[S.back(rep[k],act(i,S.at(rep[k],r)))];assert(b>=0);
   f.push_back({i,b});}
  assert(mass[k]*f.size()==N);
  fix.push_back(f);
 }else fix.push_back({{0,0}});
 cerr<<"Initialized H "<<clock()/1e6<<endl;
 }
 Key rank(int x,int y,int u){
  auto&l=hp[x];int i=H.back(l,y),j=H.back(l,u);
  int k=cls[z.idx[x]].at(i);
  auto&b=transport.at(z.root[x]).at(i);
  int left=mulidx[H.at(l,H.at(b,r))],right=mulidx[S.back(rep[k],H.back(b,j))];
  assert(left>=0&&right>=0);
  return {k,mod[left],mod[right]};
 }
 I canon(I f){
  if(f.size()==1)return f;
  I low;for(int i:V){I b;for(int j:f)b.push_back(m(m(i,j),in[i]));sort(b.begin(),b.end());if(low.empty()||b<low)low=b;}return low;
 }
 I shift(const I&f,int x){I u;for(int j:f)u.push_back(m(m(x,j),in[x]));return canon(u);}
 map<I,int> obj;L keys;I typ;vector<Key> labels;map<Key,int> idx;vector<array<int,2>> ends;
 int object(I f){
  f=canon(f);auto it=obj.find(f);if(it!=obj.end())return it->second;
  int k=keys.size();for(int x:cos){auto b=shift(f,x);if(obj.count(b))continue;int j=keys.size();keys.push_back(b);typ.push_back(k);obj[b]=j;}
  return obj.at(f);
 }
 void parts(){
  for(int k=0;k<rep.size();k++)if(mass[k]!=1&&mass[k]%343){
   I l,b;for(auto w:fix[k])if(!mod[w[0]]){assert(!mod[w[1]]);l.push_back(w[0]);b.push_back(w[1]);}
   cerr<<"partial "<<k<<" s="<<fix[k].size()<<" d="<<l.size()<<" classes "<<object(l)<<" "<<object(b)<<endl;
   for(int i=0;i<24;i++)for(int j=0;j<24;j++){
    Key key{k,i,j};if(idx.count(key))continue;
    int n=labels.size();labels.push_back(key);
    ends.push_back({object(shift(l,cos[i])),object(shift(b,in[cos[j]]))});
    for(auto&v:fix[k]){
     Key oth{k,a(i,mod[v[0]]),a(mod[in[v[1]]],j)};
     auto x=idx.emplace(oth,n);assert(x.second||x.first->second==n);
    }
   }
  }
  map<array<int,2>,int> cnt;for(auto x:ends)cnt[{typ[x[0]],typ[x[1]]}]++;
  for(auto [r,c]:cnt)cerr<<"orbit "<<r[0]<<" "<<r[1]<<" count "<<c<<endl;
  for(int i=0;i<keys.size();i++)if(i==typ[i]){
   I ct;for(int x:keys[i])ct.push_back(conj[x]);cerr<<"type "<<i<<" size "<<count(typ.begin(),typ.end(),i)<<" outer "<<obj.at(canon(ct))<<endl;
  }
 }
};
