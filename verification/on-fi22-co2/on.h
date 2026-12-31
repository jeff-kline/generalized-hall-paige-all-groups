#pragma once
#ifdef NDEBUG
#error keep assertions
#endif
#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <cassert>
#include <map>
#include <set>
#include <unordered_map>
#include <numeric>
#include <vector>
#include <random>
#include <cstdint>
using namespace std;
using I=vector<int>;using L=vector<I>;using U=uint64_t;
const int n=245520;
const U order=460815505920ULL;
I id(){I e(n);iota(e.begin(),e.end(),0);return e;}
I operator*(const I&a,const I&b){assert(a.size()==n&&b.size()==n);I c(n);for(int j=0;j<n;j++)c[j]=a[b[j]];return c;}
I inv(const I&a){I b(n,-1);for(int j=0;j<n;j++){assert(a[j]>=0&&a[j]<n&&b[a[j]]<0);b[a[j]]=j;}return b;}
I pw(I x,int k){auto y=id();while(k){if(k&1)y=y*x;k>>=1;if(k)x=x*x;}return y;}
L readg(){L g;for(int i=1;i<=2;i++){
 ifstream in("sources/ONd2."+to_string(i));string top;getline(in,top);assert(top.substr(0,20)=="12     1245520     1");
 I a(n);for(int&j:a){in>>j;assert(in);--j;}assert(inv(a)*a==id());g.push_back(a);}return g;}
L words(L g,int k){
 ifstream f("sources/ONd2G1-max"+to_string(k)+"W1");assert(f);
 L r(32);r[1]=g[0];r[2]=g[1];string op;while(f>>op){int a,b,c;f>>a>>b;if(op=="iv")r[b]=inv(r[a]);else{f>>c;if(op=="mu")r[c]=r[b]*r[a];else if(op=="pwr")r[c]=pw(r[b],a);else abort();}assert(f);}
 return {r[1],r[2]};}
int ord(const I&x){int a=1;I vis(n);for(int i=0;i<n;i++)if(!vis[i]){int j=i,l=0;do{vis[j]=1;l++;j=x[j];}while(j!=i);a=lcm(a,l);}return a;}
struct Orbits{
 I idx,via,root;L sets;
 Orbits(){}
 Orbits(const L&g):idx(n,-1),via(n,-1),root(n,-1){for(int j=0;j<n;j++)if(idx[j]<0){
 I a{j};idx[j]=sets.size();root[j]=j;
 for(int i=0;i<a.size();i++)for(int k=0;k<g.size();k++){int b=g[k][a[i]];if(idx[b]<0){idx[b]=sets.size();via[b]=k;root[b]=j;a.push_back(b);}}
 sets.push_back(a);}}
 void show(){map<int,int> f;for(auto&x:sets)f[x.size()]++;for(auto [s,c]:f)cerr<<s<<":"<<c<<" ";cerr<<endl;}
};
L kernel(const L& g,const Orbits&o){
 L out;I t;for(auto&a:g)if(o.idx[a[0]])t=a;assert(!t.empty());I b=inv(t);
 for(auto&a:g)if(o.idx[a[0]]){out.push_back(a*b);out.push_back(t*a);}else{out.push_back(a);out.push_back(t*a*b);}
 return out;}
