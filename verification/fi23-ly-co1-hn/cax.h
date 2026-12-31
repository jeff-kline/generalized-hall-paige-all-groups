#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <cstring>
#include <map>
#include <unordered_map>
#include <iostream>
#include <fstream>
#include <random>
using namespace std;
constexpr int N=24;
using M=array<unsigned,N>;using L=vector<M>;using I=vector<int>;
M identity(){M a;for(int i=0;i<N;i++)a[i]=1<<i;return a;}
const M one=identity();
unsigned eval(unsigned x,const M&a){unsigned y=0;while(x){y^=a[__builtin_ctz(x)];x&=x-1;}return y;}
M operator*(const M&x,const M&y){M v;for(int i=0;i<N;i++)v[i]=eval(x[i],y);return v;}
M inv(M m){M w=one;
 for(int i=0;i<N;i++){int k=i;while(k<N&&!(m[k]>>i&1))k++;assert(k<N);swap(m[k],m[i]);swap(w[k],w[i]);
 for(int j=0;j<N;j++)if(j!=i&&(m[j]>>i&1))m[j]^=m[i],w[j]^=w[i];}assert(m==one);return w;}
M read(string s){ifstream f("co/"+s);int r,p,n,b;f>>r>>p>>n>>b;assert(r==1&&p==2&&n==N&&b==N);M x{};for(auto&v:x)for(int j=0;j<N;j++){char c;f>>c;assert(f&&(c=='0'||c=='1'));v|=(c-'0')<<j;}return x;}
M pw(const M&a,int n){if(!n)return one;if(n==1)return a;M u=pw(a,n/2);return n%2?u*u*a:u*u;}
int order(M a){M b=a;for(int i=1;i<=128;i++){if(b==one)return i;b=b*a;}abort();}
L G={read("a"),read("b")};
L word(string s){
 ifstream in("co/"+s);L g(20);g[1]=G[0];g[2]=G[1];string op;int a,b,c;
 while(in>>op){in>>a>>b;if(op=="iv")g[b]=inv(g[a]);else{in>>c;assert(op=="mu");g[c]=g[a]*g[b];}}return{g[1],g[2]};}
L H=word("h");
mt19937 rng(623);
M walk(const L&g,int n=24){M x=one;while(n--)x=x*g[rng()%g.size()];return x;}
M conj(M x,M g){return inv(g)*x*g;}
M axis(M x){return min(x,x*x);}
bool commute(M x,M y){return x*y==y*x;}
M getA(){for(int i=0;i<3000;i++){M x=walk(H);int n=order(x);if(n%3)continue;M a=axis(pw(x,n/3));if(axis(conj(a,H[0]))==a&&axis(conj(a,H[1]))==a){cerr<<"axis trial "<<i<<" "<<commute(a,H[0])<<commute(a,H[1])<<endl;return a;}}abort();}
struct hashM{size_t operator()(const M&v)const{return v[0]*1243975735671ULL+v[2]*4257731ULL+v[3];}};
L orbit(M a,L h,size_t limit=1600000){
 L v{a};unordered_map<M,int,hashM>seen;seen[a]=0;L iv;for(auto&g:h)iv.push_back(inv(g));
 for(int i=0;i<v.size()&&v.size()<limit;i++)for(int j=0;j<h.size();j++){auto w=axis(iv[j]*v[i]*h[j]);if(seen.emplace(w,v.size()).second)v.push_back(w);}
 return v;}
