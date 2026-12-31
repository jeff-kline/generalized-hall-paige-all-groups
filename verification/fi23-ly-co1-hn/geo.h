#pragma once
#include "compact.h"
L words2(L gs,string name,int num){
 L r(32);r[1]=gs[0];r[2]=gs[1];ifstream f("sources/"+name+"G1-max"+to_string(num)+"W1");assert(f);
 string op;while(f>>op){int a,b,c;if(op=="oup"){int n;f>>n;L out;for(int i=0;i<n;i++){f>>a;out.push_back(r[a]);}return out;}f>>a>>b;if(op=="iv")r[b]=inv(r[a]);else{f>>c;if(op=="mu")r[c]=r[b]*r[a];else if(op=="pwr")r[c]=power(r[b],a);else abort();}assert(f);}
 return {r[1],r[2]};}
vector<I> orbitlist(const L&g){
 I seen(g[0].size());vector<I> all;for(int i=0;i<seen.size();i++)if(!seen[i]){
 I v{i};seen[i]=1;for(int j=0;j<v.size();j++)for(auto&x:g)if(!seen[x[v[j]]]){v.push_back(x[v[j]]);seen[v.back()]=1;}
 all.push_back(v);}
 stable_sort(all.begin(),all.end(),[](auto&a,auto&b){return a.size()<b.size();});return all;}
void show(const L&g){
 auto a=orbitlist(g);
 map<int,int> d;for(auto&v:a){d[v.size()]++;if(v.size()<25){for(int x:v)cerr<<x<<",";cerr<<" ";}}
 cerr<<endl;for(auto [n,c]:d)cerr<<n<<":"<<c<<" ";cerr<<endl;}
