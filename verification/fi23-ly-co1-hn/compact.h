#pragma once
#ifdef NDEBUG
#error checks required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>
#include <unordered_map>
#include <memory>
using namespace std;
using U=uint64_t;using I=vector<int>;using T=vector<uint16_t>;using L=vector<T>;
T id(int n){T x(n);iota(x.begin(),x.end(),0);return x;}
T operator*(const T&a,const T&b){assert(a.size()==b.size());T x(b.size());for(int i=0;i<b.size();i++)x[i]=a[b[i]];return x;}
T inv(const T&x){T y(x.size());for(int j=0;j<x.size();j++)y[x[j]]=j;return y;}
T power(T a,int k){if(k<0)return power(inv(a),-k);T b=id(a.size());while(k){if(k&1)b=b*a;k/=2;if(k)a=a*a;}return b;}
struct Hash{size_t operator()(const T&g)const{U z=0;for(int i=0;i<min(13,int(g.size()));i++)z=z*6353+g[i];return z;}};
L close(L gen,int bound){
 unordered_map<T,int,Hash> seen;L ans{id(gen[0].size())};seen.emplace(ans[0],0);
 for(int i=0;i<ans.size();i++)for(auto&h:gen){T y=ans[i]*h;if(seen.emplace(y,1).second){ans.push_back(std::move(y));if(ans.size()>bound)return {};}}
 return ans;}
L readg(string name){
 L p;for(int i:{1,2}){ifstream f("sources/"+name+"."+to_string(i));int a,b,n,d;f>>a>>b>>n>>d;assert(f&&n<65536&&n>0&&d==1);
 T t(n);for(auto&j:t){int v;f>>v;assert(f&&v>0&&v<=n);j=v-1;}assert(t*inv(t)==id(n));p.push_back(t);}
 return p;}
L evalword(string name,int num){
 L gs=readg(name),r(32);r[1]=gs[0];r[2]=gs[1];ifstream f("sources/"+name+"G1-max"+to_string(num)+"W1");assert(f);
 string op;while(f>>op){int a,b,c;f>>a>>b;if(op=="iv")r[b]=inv(r[a]);else{f>>c;if(op=="mu")r[c]=r[b]*r[a];else if(op=="pwr")r[c]=power(r[b],a);else abort();}assert(f);}
 return {r[1],r[2]};}
L pcore(string name,int w,int p,int size){
 L gs=evalword(name,w);T e=id(gs[0].size());L gens;T x=e;mt19937 rng(232);
 for(int i=0;i<1200;i++){
 x=x*gs[rng()%2];T z=x;int o=1;while(z!=e&&o<=200){z=z*x;o++;}if(o>200||o%p!=0)continue;
 while(o%p==0)o/=p;z=power(x,o);
 L u=gens;u.push_back(z);auto v=close(u,size);if(v.size()==0)continue;
 unordered_map<T,int,Hash> seen;for(auto &q:v)seen.emplace(q,0);
 bool change=true;while(change&&v.size()){
 change=false;
 for(auto &h:gs){for(int j=0;j<u.size();j++){T a=h*u[j]*inv(h);if(!seen.count(a)){u.push_back(a);v=close(u,size);
 seen.clear();for(auto &q:v)seen.emplace(q,0);change=true;break;}}if(change)break;}}
 if(v.size()==size){cerr<<name<<" found V "<<size<<" after "<<i+1<<"\n";return v;}
 if(v.size())gens=u;
 }
 abort();}
struct Level{
 int b;I ls,idx; L tr,back;L sg;
 Level(int a,int n):b(a),idx(n,-1){add(id(n));}
 void add(T g){int x=g[b];assert(idx[x]<0);idx[x]=ls.size();ls.push_back(x);back.push_back(inv(g));tr.push_back(std::move(g));}
 void extend(const T&h){
 sg.push_back(h);
 for(int i=0;i<ls.size();i++)for(auto&g:sg)if(idx[g[ls[i]]]<0)add(g*tr[i]);
 }
};
struct Chain{
 int n;U ord;vector<Level> layers;vector<U> orders;
 Chain(L gens,U order):n(gens[0].size()),ord(order){
 mt19937 rng(8721);T e=id(n);U running=1;T g=e;int step=0;
 while(running<ord){
 assert(++step<100000);for(int i=0;i<6;i++)g=gens[rng()%gens.size()]*g;
 T x=g;int j=0;
 for(auto &l:layers){int t=l.idx[x[l.b]];if(t<0)break;if(t)x=l.back[t]*x;j++;}
 if(x==e)continue;
 if(j==layers.size()){int i=0;while(x[i]==i)i++;layers.emplace_back(i,n);}
 for(int i=0;i<=j;i++)layers[i].extend(x);
 running=1;for(auto&l:layers)running*=l.ls.size();assert(running<=ord);
 }
 U k=ord;cerr<<"order "<<ord<<" levels";for(auto&l:layers){orders.push_back(k);cerr<<" "<<l.b<<"."<<l.ls.size();k/=l.ls.size();}orders.push_back(k);assert(k==1);cerr<<"\n";
 }
};
struct Node{
 // Canonical mixed radix for U backslash G. If U is trivial, no node is needed.
 I off,sub;vector<unique_ptr<Node>> kids;I roots,starts;L inverse;
 vector<const uint16_t*> first,second;
 Node(Chain&c,int at,L u){
 auto&l=c.layers[at];int n=l.ls.size();off.assign(n,-1);sub.assign(n,-1);first.resize(n);second.resize(n);
 if(at+1<c.layers.size())for(auto &v:u)inverse.push_back(inv(v));
 int start=0;for(int a:l.ls)if(off[l.idx[a]]<0){
 I keep;int j=roots.size();roots.push_back(a);starts.push_back(start);
 int k=0;for(auto &v:u){int b=l.idx[v[a]];if(v[a]==a)keep.push_back(k);
 if(off[b]<0){off[b]=start;sub[b]=j;if(!inverse.empty()){first[b]=inverse[k].data();second[b]=l.back[l.idx[a]].data();}}k++;}
 if(keep.size()==1)kids.push_back(nullptr);else{L stab;for(int h:keep)stab.push_back(l.back[l.idx[a]]*u[h]*l.tr[l.idx[a]]);kids.push_back(make_unique<Node>(c,at+1,std::move(stab)));}
 start+=c.orders[at+1]/keep.size();}
 assert(start==c.orders[at]/u.size());
 }
};
struct Slots{
 Chain &c;int n;Node root;
 Slots(Chain&cc,L&v):c(cc),n(cc.ord/v.size()),root(cc,0,v){assert(c.ord%v.size()==0&&c.ord/v.size()<500000000);}
 template<class F>int rank(F act)const{
 const Node*p=&root;int z=0;array<const uint16_t*,32> prev;
 int j=0,s=0;
 for(auto&l:c.layers){int a=act(l.b);for(int i=0;i<s;i++)a=prev[i][a];int h=l.idx[a];assert(h>=0);
 if(p){assert(p->off[h]>=0);z+=p->off[h];prev[s++]=p->first[h];prev[s++]=p->second[h];p=p->kids[p->sub[h]].get();}
 else{z+=h*c.orders[j+1];prev[s++]=l.back[h].data();}
 j++;}
 assert(z>=0&&z<n);return z;
 }
 T unrank(int z)const{
 T g=id(c.n);const Node*p=&root;int j=0;for(auto&l:c.layers){
 int h;if(p){int a=upper_bound(p->starts.begin(),p->starts.end(),z)-p->starts.begin()-1;
 h=l.idx[p->roots[a]];z-=p->starts[a];p=p->kids[a].get();}
 else {h=z/c.orders[j+1];z%=c.orders[j+1];}
 if(h)g=g*l.tr[h];j++;}
 assert(z==0);return g;}
};
struct Table{
 string name;int p;L v;Chain c;Slots sl;I cell;vector<I> rep;map<pair<int,int>,I> groups;
 T outer;
 Table(string s,U ord,int w,int prime,int size,int bits=2):name(s),p(size),v(pcore(s,w,prime,size)),c(evalword(s,1),ord),sl(c,v){
 cell.assign(sl.n*bits,-1);rep.resize(bits);auto gs=readg(s);outer=gs[0];
 for(int b=0;b<bits;b++)for(int i=0;i<sl.n;i++)if(cell[i+b*sl.n]<0){
 int j=rep[b].size();rep[b].push_back(i);T g=sl.unrank(i);assert(sl.rank([&](int a){return g[a];})==i);
 int n=0;for(auto &x:v){
 int k=sl.rank([&](int a){return g[x[a]];})+b*sl.n;
 if(cell[k]<0){cell[k]=j;n++;}else assert(cell[k]==j);}
 assert(p%n==0);groups[{b,n}].push_back(j);}
 for(auto&[q,w]:groups)cerr<<" "<<q.first<<"/"<<q.second<<":"<<w.size();cerr<<endl;
 }
};
