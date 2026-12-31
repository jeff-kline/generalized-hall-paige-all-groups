#include "jmat.h"
#include <functional>
int main(){
assert(order(a)==2&&order(b)==4&&order(a*b)==37&&order(a*b*a*b*b)==10&&order(t)==3);
for(auto&h:H)assert(commute(a,h));
M A{};for(int k=0;k<2000;k++){auto g=walk(H);int r=order(g);if(r%33)continue;A=axis(pw(g,r/3));cout<<k<<" "<<r<<endl;break;}
assert(order(A)==3);
Orb e(A,H,true,5000);assert(e.v.size()==4096);
Orb x(conj(a,t4),H,false,20000);assert(x.v.size()==18480);
int n=x.v.size();I ix(n,-1),free,fixed;
for(int j=0;j<n;j++)if(ix[j]<0){int k=x.idx.at(conj(x.v[j],A));if(k==j){ix[j]=-2;fixed.push_back(j);continue;}
 int l=x.idx.at(conj(x.v[k],A));assert(j!=l&&k!=l&&ix[k]==-1&&ix[l]==-1);
 ix[j]=ix[k]=ix[l]=free.size();free.push_back(j);}
assert(free.size()==5775&&fixed.size()==1155);
auto P=e.subgroup(6);for(auto&g:P)assert(axis(conj(A,g))==A&&commute(a,g));
Orb z(x.v[fixed.back()],P);assert(z.v.size()==fixed.size());
I neigh;auto h=inv(t4);
for(int i=0;i<n;i++)if(x.idx.count(conj(x.v[i],h)))neigh.push_back(i);
cout<<"X4 self degree "<<neigh.size()<<endl;
auto get=[&](int j){
 I v=neigh,w;
 while(j)w.push_back(x.step[j]),j=x.par[j];reverse(w.begin(),w.end());
 for(int k:w)for(auto&d:v)d=x.act[k][d];return v;};
int c=0;for(int i:get(fixed.back()))c+=ix[i]==-2;
assert(c);cout<<"fixed "<<fixed.size()<<" fixed neighbors "<<c<<endl;
vector<I> edges;for(int j:free){I v;for(int i:get(j))if(ix[i]>=0)v.push_back(ix[i]);edges.push_back(v);}
I mate(free.size(),-1),seen(free.size(),-1);int clock=0;
function<bool(int)> go=[&](int j){
 if(seen[j]==clock)return false;seen[j]=clock;
 for(int k:edges[j])if(mate[k]<0){mate[k]=j;return true;}
 for(int k:edges[j])if(go(mate[k])){mate[k]=j;return true;}return false;};
for(int j=0;j<free.size();j++){clock++;assert(go(j));}
I used(free.size());for(int k=0;k<free.size();k++){int j=mate[k];assert(j>=0&&!used[j]++&&find(edges[j].begin(),edges[j].end(),k)!=edges[j].end());}
cout<<"free orbit permutation "<<free.size()<<endl;
}
