#include "probe.h"
struct Geometry:Model{
 vector<I> mm;I inverse,phi,gens;unordered_map<T,int,Hash> vid;
 Geometry(string s,int w):Model(s,w),mm(p,I(p)),inverse(p){
 for(int i=0;i<p;i++)vid.emplace(v[i],i);
 for(int i=0;i<p;i++){inverse[i]=vid.at(inv(v[i]));for(int j=0;j<p;j++)mm[i][j]=vid.at(v[i]*v[j]);}
 I h;int ell=s=="Hed2"?7:3;
 for(int i=0;i<p;i++){int u=0;for(int j=0;j<ell;j++)u=mm[u][i];h.push_back(u);
 for(int j=0;j<p;j++)h.push_back(mm[mm[i][j]][inverse[mm[j][i]]]);}
 phi=span(h);cerr<<"Frattini "<<phi.size()<<endl;I a{0};for(int i=1;i<p;i++)if(!count(a.begin(),a.end(),i)){gens.push_back(i);a=span(gens);}
 }
 I span(I x){
 sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end());I a{0},seen(p);seen[0]=1;
 for(int i=0;i<a.size();i++)for(int j:x){int u=mm[a[i]][j];if(!seen[u]){seen[u]=1;a.push_back(u);}}
 sort(a.begin(),a.end());return a;}
 I intersect(const T&g){I h;int base=sl.rank([&](int j){return g[j];});
 for(int i=0;i<p;i++)if(sl.rank([&](int j){return g[v[i][j]];})==base)h.push_back(i);return h;}
 I orbit(I u){I z=u;for(int i=0;i<p;i++){I y;for(int j:u)y.push_back(mm[mm[i][j]][inverse[i]]);sort(y.begin(),y.end());z=min(z,y);}return z;}
 void analyze(int size){
 auto&R=groups.at({0,size});int n=R.size();map<pair<I,I>,int> pairs;map<I,int> num;map<int,int> dim;
 for(int a:R){auto x=sl.unrank(rep[0][a]);I b=intersect(x),d=intersect(inv(x));
 assert(b.size()*size==p&&b.size()==d.size());I u=orbit(b),w=orbit(d);pairs[{w,u}]++;num[w]++;
 b.insert(b.end(),phi.begin(),phi.end());dim[p/span(b).size()]++;}
 cerr<<"size="<<size<<" lines="<<num.size()<<" pairs="<<pairs.size()<<" dim";for(auto&x:dim)cerr<<" "<<x.first<<":"<<x.second;cerr<<endl;
 for(auto&x:num){for(auto&y:num)cerr<<" "<<pairs[{x.first,y.first}];cerr<<endl;}
 }
};
