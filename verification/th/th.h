#pragma once
#include <vector>
#include <array>
#include <cassert>
#include <cstring>
#include <map>
#include <set>
#include <unordered_map>
#include <fstream>
#include <iostream>
#include <random>
#include <algorithm>
#include <numeric>
#include <functional>
#include <sstream>
#include <ctime>
using namespace std;
using U=unsigned long long;constexpr int N=248;
using V=array<U,4>;using M=array<V,N>;using L=vector<M>;using I=vector<int>;using P=vector<I>;
M identity(){M a{};for(int i=0;i<N;i++)a[i][i>>6]=U(1)<<(i&63);return a;}
const M one=identity();
V operator^(const V&a,const V&b){return {a[0]^b[0],a[1]^b[1],a[2]^b[2],a[3]^b[3]};}
M operator^(const M&a,const M&b){M r;for(int i=0;i<N;i++)r[i]=a[i]^b[i];return r;}
int bit(const V&v,int i){return (v[i>>6]>>(i&63))&1;}
M operator*(const M&x,const M&y){
 M a{};V table[256];table[0]={};
 for(int k=0;k<31;k++){
 for(int l=0;l<8;l++)for(int j=0;j<(1<<l);j++)table[j+(1<<l)]=table[j]^y[k*8+l];
 for(int i=0;i<N;i++)a[i]=a[i]^table[reinterpret_cast<const unsigned char*>(&x[i])[k]];}
 return a;}
M inv(M m){M w=one;
 for(int i=0;i<N;i++){int k=i;while(k<N&&!bit(m[k],i))k++;assert(k<N);swap(m[k],m[i]);swap(w[k],w[i]);
 for(int j=0;j<N;j++)if(j!=i&&bit(m[j],i))m[j]=m[j]^m[i],w[j]=w[j]^w[i];}assert(m==one);return w;}
int rk(M x){int r=0;for(int i=0;i<N;i++){int j=r;while(j<N&&!bit(x[j],i))j++;if(j==N)continue;swap(x[r],x[j]);for(int k=r+1;k<N;k++)if(bit(x[k],i))x[k]=x[k]^x[r];r++;}return r;}
M rd(string s){ifstream f("th/"+s);int r,p,n,b;f>>r>>p>>n>>b;assert(r==1&&p==2&&n==N&&b==N);M x{};for(auto&v:x)for(int j=0;j<N;j++){char c;f>>c;assert(f&&(c=='0'||c=='1'));v[j>>6]|=U(c-'0')<<(j&63);}return x;}
M pw(const M&a,int n){if(!n)return one;if(n==1)return a;M u=pw(a,n/2);return n%2?u*u*a:u*u;}
int order(const M&a){M b=a;for(int i=1;i<=128;i++){if(b==one)return i;b=b*a;}abort();}
M a=rd("a"),b=rd("b");
L word(string s){
 ifstream in("th/"+s);L g(32);g[1]=a;g[2]=b;string op;int r,j,k;
 while(in>>op){in>>r>>j;if(op=="iv")g[j]=inv(g[r]);else{in>>k;if(op=="mu")g[k]=g[r]*g[j];else{assert(op=="pwr");g[k]=pw(g[j],r);}}}return{g[1],g[2]};}
mt19937 rng(623);
M walk(const L&g,int n=24){M x=one;while(n--)x=x*g[rng()%g.size()];return x;}
M conj(const M&x,const M&g){return inv(g)*x*g;}
M axis(const M&x){return min(x,x*x);}
bool commute(const M&x,const M&y){return x*y==y*x;}
struct hashM{size_t operator()(const M&v)const{return U(v[0][0])*1243975735671ULL+U(v[2][0])*4257731ULL+U(v[3][0]);}};
struct Orb{
 L gen,giv,v;P act;I par,step;unordered_map<M,int,hashM> idx;
 Orb(M z,const L&g,bool line=false,int lim=1000):gen(g){
 for(auto&h:gen)giv.push_back(inv(h));act.resize(g.size());
 if(line)z=axis(z);
 v.push_back(z);idx[z]=0;par.push_back(0);step.push_back(-1);
 for(int i=0;i<v.size();i++)for(int j=0;j<g.size();j++){
 M x=giv[j]*v[i]*gen[j];if(line)x=axis(x);
 auto [it,f]=idx.emplace(x,v.size());if(f){par.push_back(i);step.push_back(j);v.push_back(x);if(v.size()>lim)return;}act[j].push_back(it->second);}
 }
 M down(int i){M r=one;while(i)r=r*giv[step[i]],i=par[i];return r;}
 L subgroup(int n){L t;while(t.size()<n){int i=rng()%v.size(),k=rng()%gen.size();auto x=inv(down(i))*gen[k]*down(act[k][i]);t.push_back(x);}return t;}
};
M center(const L&g,int p){
 for(int k=0;k<500;k++){
 M r=walk(g);int l=order(r);if(l%p)continue;auto u=pw(r,l/p);
 if(p==3)u=axis(u);
 bool ok=true;for(auto&h:g){auto v=conj(u,h);ok&=p==2?v==u:axis(v)==u;}
 if(ok){cerr<<"center "<<p<<" at "<<k<<" order "<<l<<" rank "<<rk(one^u)<<endl;return u;}
 }abort();}
