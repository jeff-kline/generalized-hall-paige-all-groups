#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <numeric>
#include <map>
#include <set>
#include <random>
#include <string>
using namespace std;
using I=vector<int>;using L=vector<I>;using U=unsigned long long;
const int N=306936;
I id(int n=N){I x(n);iota(x.begin(),x.end(),0);return x;}
I inv(const I&a){I b(a.size(),-1);for(int i=0;i<a.size();i++){assert(a[i]>=0&&a[i]<a.size()&&b[a[i]]<0);b[a[i]]=i;}return b;}
I operator*(const I&x,const I&y){I v(x.size());for(int i=0;i<v.size();i++)v[i]=y[x[i]];return v;}
I rd(string s){ifstream f("f24/"+s);string q;getline(f,q);I v(N);for(auto&x:v){f>>x;assert(f);x--;}inv(v);return v;}
I power(I a,int k){I b=id();while(k){if(k&1)b=b*a;k/=2;if(k)a=a*a;}return b;}
int ord(const I&x){int n=1;I seen(N);for(int i=0;i<N;i++)if(!seen[i]){int j=i,s=0;do{j=x[j];seen[j]=1;s++;}while(j!=i);n=lcm(n,s);}return n;}
I rev(I w){reverse(w.begin(),w.end());for(int&i:w)i^=1;return w;}
L sym(L v){L r;for(auto&a:v){r.push_back(a);r.push_back(inv(a));}return r;}
I app(I v,const L&g,const I&w){for(int k:w)for(auto&u:v)u=g[k][u];return v;}
I operator+(I a,const I&b){a.insert(a.end(),b.begin(),b.end());return a;}
struct Orbit{
 I par=I(N,-1),step=I(N),cl=I(N,-1);L o;
 Orbit(){}
 Orbit(const L&g,int f=0){
 for(int a=f;a<N+f;a++){int i=a%N;if(par[i]>=0)continue;
 I v{i};par[i]=i;cl[i]=o.size();
 for(int j=0;j<v.size();j++)for(int k=0;k<g.size();k++){int u=v[j],b=g[k][u];if(par[b]<0){par[b]=u;step[b]=k;cl[b]=cl[i];v.push_back(b);}}
 o.push_back(std::move(v));}}
 I down(int x)const{I v;while(x!=par[x])v.push_back(step[x]^1),x=par[x];return v;}
 I up(int x)const{return rev(down(x));}
 void print()const{map<int,int>m;for(auto&v:o)m[v.size()]++;for(auto [s,n]:m)cout<<s<<"x"<<n<<" ";cout<<endl;}
};
mt19937 rng24(231);
L stabil(const L&G,const Orbit&o,int x,int count=4){
 const I&v=o.o[o.cl[x]];assert(v[0]==x);
 L t;int n=v.size();
 for(int i=0;i<count;i++){
 int y=v[rng24()%n],k=rng24()%G.size();I w=o.up(y)+I{k}+o.down(G[k][y]);
 auto z=app(id(),G,w);assert(z[x]==x);if(z==id()){i--;continue;}t.push_back(z);}
 return sym(t);}
struct Fischer{
 I a=rd("a"),b=rd("b");L G=sym({a*b,b*a});Orbit all=Orbit(G);
 L H;int p,n,f;Orbit base;
 I axis(int x){I g=app(id(),G,all.down(p)+all.up(x));return inv(g)*a*g;}
 Fischer(){
 assert(ord(a)==2&&ord(b)==8&&ord(a*b)==29&&all.o.size()==1);
 // build centralizer generators from noncommuting conjugates
 L l;while(l.size()<4){I g=app(id(),G,all.up(rng24()%N));
 I x=inv(g)*a*g;if(ord(a*x)!=3)continue;
 I d=x*a*inv(g);assert(d*a==a*d);l.push_back(d);}
 H=sym(l);base=Orbit(H);base.print();assert(base.o.size()==3);
 for(auto&v:base.o){if(v.size()==1)p=v[0];else if(v.size()==31671)n=v[0];else{assert(v.size()==275264);f=v[0];}}
 assert(a[p]==p);for(int i=0;i<N;i++)assert((a[i]==i)==(base.cl[i]!=base.cl[f]));
 assert(ord(a*axis(n))==2&&ord(a*axis(f))==3);
 }
};
int action(int i,const L&g,const I&w){for(int j:w)i=g[j][i];return i;}
struct Pairs{
 Fischer& t;
 int q;I b,u,w;L K,D;Orbit k;vector<L> fixes;vector<pair<int,int>> names;
 vector<I> key;
 vector<U> deg;I inverse;L reps,ix;
 I trans(int x,int y){
 I g=app(id(),t.G,t.all.down(t.p)+t.all.up(x));int j=inv(g)[y];
 assert(t.base.cl[j]==t.base.cl[q]);
 auto h=app(id(),t.H,t.base.up(j))*g;
 assert(h[t.p]==x&&h[q]==y);return h;}
 int rank(int x,int y){int r=ix.at(k.cl[x]).at(action(y,K,k.down(x)));assert(r>=0);return r;}
 Pairs(Fischer& t,int q):t(t),q(q),b(t.axis(q)),u(t.a*b),w(trans(q,t.p)),K(stabil(t.H,t.base,q,5)),k(K){
 k.print();int z=ord(u);assert(z==(q==t.n?2:3));D=K;D.push_back(w);D.push_back(inv(w));if(z==3)D.push_back(u),D.push_back(inv(u));
 for(auto&a:k.o){
 int x=a[0];I ax=t.axis(x);auto R=a.size()==1?K:stabil(K,k,x,10);fixes.push_back(R);Orbit o(R);I ind(N,-1);
 for(auto&v:o.o){
 bool rel=(v[0]!=x&&((ax[v[0]]==v[0])==(q==t.n)));
 if(!rel)continue;
 for(int i:v)ind[i]=names.size();
 names.emplace_back(x,v[0]);deg.push_back(U(a.size())*v.size());}
 ix.push_back(std::move(ind));}
 U sum=0;for(auto d:deg)sum+=d;assert(sum==U(N)*t.base.o[t.base.cl[q]].size());
 for(auto[x,y]:names){
 assert(rank(x,y)==reps.size());I g=trans(x,y);auto d=inv(g);
 inverse.push_back(rank(d[t.p],d[q]));reps.push_back(std::move(g));}
 assert(inv(inverse)==inverse);
 }
};
