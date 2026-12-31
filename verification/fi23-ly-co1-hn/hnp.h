#include <algorithm>
#include <array>
#include <fstream>
#include <sstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <map>
#include <unordered_map>
#include <string>
#include <cassert>
using namespace std;
using I=vector<int>;using L=vector<I>;using U=unsigned long long;
constexpr int N=1140000;
I id(int n=N){I x(n);iota(x.begin(),x.end(),0);return x;}
I inv(const I&a){I b(a.size(),-1);for(int i=0;i<a.size();i++){assert(a[i]>=0&&a[i]<a.size()&&b[a[i]]<0);b[a[i]]=i;}return b;}
I operator*(const I&x,const I&y){I v(x.size());for(int i=0;i<v.size();i++)v[i]=y[x[i]];return v;}
I rd(string s){ifstream f("hn/"+s);string q;getline(f,q);I v(N);for(auto&x:v){f>>x;assert(f);x--;}inv(v);return v;}
L orb(const L&g){I seen(g[0].size());L vs;for(int i=0;i<seen.size();i++)if(!seen[i]){seen[i]=1;I v{i};for(int j=0;j<v.size();j++)for(auto&h:g){int k=h[v[j]];if(!seen[k]){seen[k]=1;v.push_back(k);}}vs.push_back(std::move(v));}stable_sort(vs.begin(),vs.end(),[](auto&a,auto&b){return a.size()<b.size();});return vs;}
L inside(const L&g){
 auto&a=g[0];auto&b=g[1];auto c=a*b;auto d=c*b;auto e=c*d;auto f=c*e;auto u=f*e;auto j=c*u*d;return {a,j*j*j*j*j};}
map<int,int> lens(const I&t){map<int,int>m;for(auto&a:orb({t}))m[a.size()]++;return m;}
void cycle(const I&t){for(auto&[a,b]:lens(t))cerr<<a<<":"<<b<<" ";cerr<<endl;}
L init(){L g{rd("a"),rd("b")};assert(g[0]*g[0]==id()&&g[1]*g[1]*g[1]==id());return g;}
I outer(const L&g,I u,int p,int q){
 L h{g[0],std::move(u)};I f(N,-1),v{p};f[p]=q;
 for(int i=0;i<v.size();i++)for(int j=0;j<2;j++){int k=g[j][v[i]],b=h[j][f[v[i]]];if(f[k]<0)f[k]=b,v.push_back(k);else assert(f[k]==b);}
 assert(v.size()==N);inv(f);return f;}
