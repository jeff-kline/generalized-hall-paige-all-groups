#include <vector>
#include <array>
#include <cassert>
#include <cstring>
#include <map>
#include <unordered_map>
#include <iostream>
#include <fstream>
#include <random>
#include <algorithm>
using namespace std;
using U=unsigned long long;using V=__uint128_t;
constexpr int N=112;
using M=array<V,N>;using L=vector<M>;using I=vector<int>;
M identity(){M a;for(int i=0;i<N;i++)a[i]=V(1)<<i;return a;}
const M one=identity();
M operator*(const M&x,const M&y){
 V table[14][256];for(int k=0;k<14;k++){auto b=table[k];b[0]=0;for(int j=1;j<256;j++)b[j]=b[j&(j-1)]^y[8*k+__builtin_ctz(j)];}
 M a{};for(int i=0;i<N;i++)for(int j=0;j<14;j++)a[i]^=table[j][unsigned(x[i]>>(8*j))&255];return a;}
M inv(M m){M w=one;
 for(int i=0;i<N;i++){int k=i;while(k<N&&!(m[k]>>i&1))k++;assert(k<N);swap(m[k],m[i]);swap(w[k],w[i]);
 for(int j=0;j<N;j++)if(j!=i&&(m[j]>>i&1))m[j]^=m[i],w[j]^=w[i];}assert(m==one);return w;}
M read(string s){ifstream f("j4/"+s);int r,p,n,b;f>>r>>p>>n>>b;assert(r==1&&p==2&&n==N&&b==N);M x{};for(auto&v:x)for(int j=0;j<N;j++){char c;f>>c;assert(f&&(c=='0'||c=='1'));v|=V(c-'0')<<j;}return x;}
M pw(const M&a,int n){if(!n)return one;if(n==1)return a;M u=pw(a,n/2);return n%2?u*u*a:u*u;}
int order(M a){M b=a;for(int i=1;i<=128;i++){if(b==one)return i;b=b*a;}abort();}
M a=read("a"),b=read("b");
M comm(M x,M y){return inv(x)*inv(y)*x*y;}
M h1=pw(comm(a,b),5)*pw(a*b*b,6),v1=b*a*b*b*a*b,v2=a*b*a*b*a*b,h2=v1*pw(comm(a,v1),5)*v2*pw(comm(a,v2),5);
L H{h1,h2};
mt19937 rng(623);
M walk(const L&g,int n=24){M x=one;while(n--)x=x*g[rng()%g.size()];return x;}
M conj(M x,M g){return inv(g)*x*g;}
M axis(M x){return min(x,x*x);}
bool commute(M x,M y){return x*y==y*x;}
struct hashM{size_t operator()(const M&v)const{return U(v[0])*1243975735671ULL+U(v[2])*4257731ULL+U(v[3]);}};
struct Orb{
 L gen,giv,v;vector<I> act;I par,step;unordered_map<M,int,hashM> idx;
 Orb(M z,L g,bool line=false,int lim=250000):gen(g){
 for(auto&h:gen)giv.push_back(inv(h));act.resize(g.size());
 if(line)z=axis(z);
 v.push_back(z);idx[z]=0;par.push_back(0);step.push_back(-1);
 for(int i=0;i<v.size();i++)for(int j=0;j<g.size();j++){
 M x=giv[j]*v[i]*gen[j];if(line)x=axis(x);
 auto [it,f]=idx.emplace(x,v.size());if(f){par.push_back(i);step.push_back(j);v.push_back(x);assert(v.size()<=lim);}act[j].push_back(it->second);}
 }
 M down(int i){M r=one;while(i)r=r*giv[step[i]],i=par[i];return r;}
 L subgroup(int n){L t;while(t.size()<n){int i=rng()%v.size(),k=rng()%gen.size();auto x=inv(down(i))*gen[k]*down(act[k][i]);t.push_back(x);}return t;}
};
M t=pw(a*b*b,4),c=a*b,d=b*a;
M t4=conj(t,pw(c,2)*pw(d,9)*pw(c,10)*pw(d,5));
