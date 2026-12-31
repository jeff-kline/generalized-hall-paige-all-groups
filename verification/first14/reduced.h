#include "geom.h"
struct Part{
 int r,m;I ids,base;T l;};
struct Reduced:Geometry{
 vector<Part> parts;
 Reduced(string s,int w):Geometry(s,w){
 L H;for(int i:groups.at({0,1}))H.push_back(sl.unrank(rep[0][i]));
 for(auto&[kv,ids]:groups){int r=kv.second;if(r==1||r==p)continue;
 map<pair<I,I>,I> W;set<I> obs;int dims=p;
 for(int i:ids){auto g=sl.unrank(rep[0][i]);I a=intersect(inv(g)),b=intersect(g);
 assert(a.size()*r==p&&a.size()==b.size());I u=orbit(a),z=orbit(b);obs.insert(u);obs.insert(z);W[{u,z}].push_back(i);
 a.insert(a.end(),phi.begin(),phi.end());b.insert(b.end(),phi.begin(),phi.end());dims=min(dims,min(p/(int)span(a).size(),p/(int)span(b).size()));}
 if(s!="Hed2")assert(dims>=9);
 auto act=[&](const T&h,I a){T hi=inv(h);for(int&x:a)x=vid.at(h*v[x]*hi);sort(a.begin(),a.end());return orbit(a);};
 int total=0;
 while(!obs.empty()){
 I origin=*obs.begin();set<I> O;for(auto &h:H)O.insert(act(h,origin));
 for(auto &a:O)assert(obs.erase(a)==1);
 I proto=W.at({origin,origin});assert(!proto.empty());
 for(auto &a:O)for(auto&b:O){assert(W.at({a,b}).size()==proto.size());total+=proto.size();}
 T l;for(auto&h:H){T x=h*t;if(act(x,origin)==origin){l=x;break;}}assert(!l.empty());T li=inv(l);
 for(auto&x:v)assert(vid.count(l*x*li));
 cerr<<"r="<<r<<" orbits "<<O.size()<<" template "<<proto.size()<<" dim>= "<<dims<<" square "<<(l*l==e)<<endl;
 parts.push_back({r,(int)O.size(),proto,origin,l});}
 assert(total==ids.size());
 }
 assert(name=="Hed2"||p/phi.size()>=9);
 parts.push_back({p,1,groups.at({0,p}),{},t});
 }
 using Mask=vector<vector<unsigned>>;
 Mask support(Part&d,int typ){
 int n=d.ids.size();assert(n<=30);L A,B;I slot(rep[0].size(),-1);T li=inv(d.l);
 for(int i=0;i<n;i++){slot[d.ids[i]]=i;auto x=sl.unrank(rep[0][d.ids[i]]);A.push_back(x);B.push_back(typ?d.l*x*(typ==1?li:d.l):x);}
 Mask Z(n,vector<unsigned>(n));for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(auto&h:v){
 int q=slot[cell[sl.rank([&](int x){return A[i][h[B[j][x]]];})]];if(q>=0)Z[i][j]|=1U<<q;}
 return Z;}
};
