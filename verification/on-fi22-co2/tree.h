#pragma once
#include "geo.h"
struct Base{
 L gs;U ord;int n;I pref;vector<Level> ls;int depth=0;vector<U>size;
 Base(L gs,U order,I pref):gs(gs),ord(order),n(gs[0].size()),pref(pref){
 T e=id(n);mt19937 rng(8721);U running=1;T g=e;
 for(int v:pref)ls.emplace_back(v,n);
 for(int s=0;running<ord;s++){
 assert(s<10000);for(int i=0;i<6;i++)g=gs[rng()%gs.size()]*g;
 T x=g;int j=0;
 for(auto &l:ls){int t=l.idx[x[l.b]];if(t<0)break;if(t)x=l.back[t]*x;j++;}
 if(x==e)continue;
 if(j==ls.size()){int i=0;while(x[i]==i)i++;for(int b:pref)if(x[b]!=b){i=b;break;}ls.emplace_back(i,n);}
 for(int i=0;i<=j;i++)ls[i].extend(x);
 running=1;for(auto&l:ls)running*=l.ls.size();assert(running<=ord);
 }
 U k=ord;cerr<<"order "<<ord<<" base";for(auto&l:ls){size.push_back(k);cerr<<" "<<l.b<<"."<<l.ls.size();k/=l.ls.size();if(count(pref.begin(),pref.end(),l.b))depth++;}while(depth>0&&ls[depth-1].ls.size()==1)depth--;size.push_back(k);assert(k==1);cerr<<" depth "<<depth<<" U "<<size[depth]<<endl;
 for(int i=0;i<depth;i++)assert(count(pref.begin(),pref.end(),ls[i].b));
 for(auto&x:ls[depth].sg)for(int a:pref)assert(x[a]==a);
 }
 bool inside(T x,int j=0)const{for(;j<ls.size();j++){auto&l=ls[j];int t=l.idx[x[l.b]];if(t<0)return false;if(t)x=l.back[t]*x;}return x==id(n);}
};
struct Tree{
 Base&c;int at,n,sz;I row;L move;I jump,number;vector<unique_ptr<Tree>> child;
 static inline mt19937 rng{22344};static inline int nodes=0;static inline U storage=0;
 Tree(Base&c,int at,L gens,int sz,vector<int>&stab):c(c),at(at),n(c.n),sz(sz){
 nodes++;auto&l=c.ls[at];int d=l.ls.size();row.assign(d,-1);
 move.resize(d);
 for(int v=0;v<d;v++)if(row[v]<0){
 int count=number.size();number.push_back(stab.size());jump.push_back(v);
 I o{v};row[v]=count;L trans;
 trans.push_back(id(n));
 I ix(d,-1);ix[v]=0;
 for(int j=0;j<o.size();j++)for(auto&g:gens){
 int b=l.idx[g[l.ls[o[j]]]];assert(b>=0);
 if(row[b]<0){row[b]=count;ix[b]=o.size();o.push_back(b);trans.push_back(g*trans[j]);}else assert(row[b]==count);}
 assert(sz%o.size()==0);int ss=sz/o.size();
 
 for(int j=1;j<o.size();j++){move[o[j]]=l.back[v]*inv(trans[j]);storage+=n*2;}
 if(at+1==c.depth){stab.push_back(ss);child.emplace_back(nullptr);continue;}
 if(ss==1){stab.insert(stab.end(),c.size[at+1]/c.size[c.depth],1);child.emplace_back(nullptr);continue;}
 L gs;
 if(o.size()==1){for(auto&g:gens)gs.push_back(l.back[v]*g*l.tr[v]);}
 else{
 vector<Level> sub;int order=1;T e=id(n),acc=e;
 for(int t=0;order<ss;t++){
 if(t==3000){cerr<<"stuck at "<<at<<" v "<<v<<" ss "<<ss<<" reached "<<order<<" orbit "<<o.size()<<" gens "<<gens.size()<<endl;abort();}
 int j=rng()%o.size();auto&g=gens[rng()%gens.size()];
 int h=l.idx[g[l.ls[o[j]]]];
 T raw=(h==v?l.back[v]:move[h])*g*trans[j]*l.tr[v];acc=raw*acc;raw=acc;T x=raw;int k=0;
 for(auto&b:sub){int u=b.idx[x[b.b]];if(u<0)break;if(u)x=b.back[u]*x;k++;}
 if(x==e)continue;
 gs.push_back(raw);if(k==sub.size()){int i=0;while(x[i]==i)i++;sub.emplace_back(i,n);}
 for(int i=0;i<=k;i++)sub[i].extend(x);
 order=1;for(auto&b:sub)order*=b.ls.size();assert(order<=ss);
 }}
 child.emplace_back(new Tree(c,at+1,gs,ss,stab));
 }
 }
 template<class F>int get(F eval)const{array<const uint16_t*,32> h;return locate(eval,h);}
 template<class F>int locate(F eval,array<const uint16_t*,32>&h)const{
 auto p=this;int z=0;
 for(int j=0;j<c.depth;j++){auto&l=c.ls[j];int a=eval(l.b);for(int i=0;i<j;i++)a=h[i][a];int t=l.idx[a];assert(t>=0);
 if(p){int u=p->row[t];z=p->number[u];h[j]=(p->move[t].empty()?l.back[t]:p->move[t]).data();p=p->child[u].get();}
 else {z+=t*(c.size[j+1]/c.size[c.depth]);h[j]=l.back[t].data();}}
 return z;}
 T rep(int z)const{
 auto p=this;auto x=id(n);
 for(int j=0;j<c.depth;j++){auto&l=c.ls[j];int t;
 if(p){int k=upper_bound(p->number.begin(),p->number.end(),z)-p->number.begin()-1;
 t=p->jump[k];if(!p->child[k])z-=p->number[k];p=p->child[k].get();}
 else{int m=c.size[j+1]/c.size[c.depth];t=z/m;z%=m;}
 if(t)x=x*l.tr[t];}
 return x;}
};
struct Geometry{
 bool co;string name;L s,H;I O;Base c;I stab;Tree tree;
 Geometry(bool co):co(co),name(co?"Co2":"F22d2"),s(co?readg(name):evalword(name,1)),H(co?evalword(name,8):words2(s,"F22",10)),O(orbitlist(H)[0]),c(s,co?42305421312000ULL:64561751654400ULL,O),tree(c,0,c.ls[c.depth].sg,c.size[c.depth],stab){
 map<int,int>a;U total=0;for(int z:stab){a[z]++;total+=c.size[c.depth]/z;}
 for(auto [d,k]:a)cerr<<d<<":"<<k<<" ";cerr<<endl;
 cerr<<"cells "<<stab.size()<<" total "<<total<<" nodes "<<Tree::nodes<<" bytes "<<Tree::storage<<" CPU "<<clock()/1e6<<endl;assert(total==c.ord/c.size[c.depth]);}
};
