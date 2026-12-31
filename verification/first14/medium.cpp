#include "small.cpp"
#include <set>
#include <map>
#include <sstream>
template<int N>using E=Perm<N>;
template<int N> E<N> inverse(const E<N>&a){E<N>b;for(int i=0;i<N;i++)b.a[a.a[i]]=i;return b;}
template<int N> E<N> readg(string name,int j){ifstream f("sources/"+name+"."+to_string(j));int a,b,c,d;f>>a>>b>>c>>d;assert(f&&c==N);E<N>g;for(auto&v:g.a){int x;f>>x;assert(f&&x>0&&x<=N);v=x-1;}assert(g*inverse(g)==E<N>::one());return g;}
template<int N>struct Aut{
 using T=E<N>;int ord;string name;vector<T>g;unordered_map<T,int,Hasher<T>> id;I outer;
 int mul(int a,int b)const{return id.at(g[a]*g[b]);}
 int inv(int a)const{return id.at(inverse(g[a]));}
 I cyc(int a)const{I c{0};for(int i=a;i;i=mul(i,a))c.push_back(i);return c;}
 I closure(I gens,int maxsize=0)const{I ans{0};set<int> found{0};for(int i=0;i<ans.size();i++)for(int x:gens){int y=mul(ans[i],x);if(found.insert(y).second){ans.push_back(y);if(maxsize&&ans.size()>maxsize)return {};}}return ans;}
 Aut(string s,int n):ord(n),name(s){
 T a=readg<N>(name,1),b=readg<N>(name,2);
 // compute the subgroup of index two by trying the three binary characters.
 id.reserve(n*2);g.reserve(n*2);I x,y;
 auto add=[&](T t){int i=g.size();if(id.emplace(t,i).second)g.push_back(t);return id.at(t);};
 add(T::one());for(int i=0;i<g.size();i++){x.push_back(add(g[i]*a));y.push_back(add(g[i]*b));assert(g.size()<=2*n);}assert(g.size()==2*n);
 I ordinals;for(int m=1;m<4;m++){I z{0};bool ok=true;
 for(int i=0;i<2*n&&ok;i++)for(int b=0;b<2;b++){int v=b?y[i]:x[i],t=z[i]^((m>>b)&1);if(z.size()==v)z.push_back(t);else if(z[v]!=t)ok=false;}
 if(ok)ordinals=z;}
 assert(ordinals.size()==2*n);
 vector<T> hh;hh.reserve(2*n);for(int i:{0,1})for(int j=0;j<2*n;j++)if(ordinals[j]==i)hh.push_back(g[j]);g.swap(hh);
 for(int j=0;j<2*n;j++)id.at(g[j])=j;
 }
 I sub,rep,cell,inside;vector<I>layers;int shift,autoel;
 void setup(I gens){
 sub=closure(gens);rep.clear();inside.clear();cell.assign(ord,-2);map<int,I>layer;
 for(int i=0;i<ord;i++)if(cell[i]==-2){
 int k=rep.size();I v{i};cell[i]=k;
 for(int j=0;j<v.size();j++)for(int h:gens)for(int u:{mul(v[j],h),mul(h,v[j])})if(cell[u]==-2){cell[u]=k;v.push_back(u);}
 assert(v.size()%sub.size()==0);if(v.size()==sub.size()){inside.insert(inside.end(),v.begin(),v.end());for(int u:v)cell[u]=-1;}
 else {layer[v.size()/sub.size()].push_back(k);rep.push_back(i);}
 }
 shift=-1;for(int a:inside)if(a&&mul(a,a)==0){shift=a;break;}
 autoel=-1;for(int a=ord;a<2*ord;a++){
 int b=mul(a,a);if(b&&autoel!=-1)continue;
 if(cell[b]!=-1)continue;
 bool ok=true;int t=inv(a);for(int h:gens)if(find(sub.begin(),sub.end(),mul(mul(a,h),t))==sub.end()){ok=false;break;}if(ok){autoel=a;if(!b)break;}}
 cerr<<name<<" gens";for(auto h:gens)cerr<<" "<<h;cerr<<" |V| "<<sub.size()<<" |H| "<<inside.size()<<" t "<<shift<<" alpha "<<autoel;
 layers.clear();for(auto&pair:layer){cerr<<" ("<<pair.first<<":"<<pair.second.size()<<")";layers.push_back(pair.second);}cerr<<"\n";
 }
};
