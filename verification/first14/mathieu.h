#ifdef NDEBUG
#error assertions required
#endif
#include "stab.h"
// p24 and p23 models. Find an involution with exactly N-16 fixed points.
// Generate its fixed set stabilizer by Schreier. Enumerate only H and transporters.
template<int N>struct Octad:Model<N>{
 using T=E<N>;using L=vector<T>;using Base=Model<N>;using Base::name;using Base::e;using Base::gens;
 static constexpr int d=N-16;I O;int mask,anchor;L v,reps,vs;array<T,N>normal;
 struct Dic{vector<U> k;I idx;int m;
 Dic(int z):k(z),idx(z),m(z-1){}
 int seat(U x)const{int p=((x*11400714819323198485ULL)>>32)&m;while(k[p]&&k[p]!=x)p=(p+1)&m;return p;}
 void put(U x,int i){int p=seat(x);assert(x&&!k[p]);k[p]=x;idx[p]=i;}
 int get(U x)const{if(!x)return -1;int p=seat(x);assert(k[p]);return idx[p];}
 } dic;
 U key(const T&g)const{
 int a=0;while(a<d&&(mask>>g.a[O[a]]&1))a++;if(a==d)return 0;
 const auto &t=normal[g.a[O[a]]];U x=0;for(int i=0;i<d;i++)x=x*32+t.a[g.a[O[i]]];return x;}
 int ix(const T&g)const{return dic.get(key(g));}
 Octad():Base("M"+to_string(N)),dic(1<<(N==23?17:21)){
 T u=e;mt19937 rng(123);for(int i=0;i<100000;i++){u=gens[rng()%2]*u;if(u*u==e){
 O.clear();for(int j=0;j<N;j++)if(u.a[j]==j)O.push_back(j);if(O.size()==d)break;}}
 assert(O.size()==d);mask=0;for(int j:O)mask|=1<<j;
 L tran{e},sch;unordered_map<int,int> mp;mp.emplace(mask,0);
 for(int i=0;i<tran.size();i++)for(auto &g:gens){T y=g*tran[i];int b=0;for(int j:O)b|=1<<y.a[j];
 if(mp.emplace(b,tran.size()).second)tran.push_back(y);
 else sch.push_back(inverse(tran[mp[b]])*y);}
 int hsize=N==23?40320:322560;
 auto gen=this->shorten(sch,hsize);auto hh=this->close(gen,hsize);assert(hh.size()==hsize&&tran.size()==(N==23?253:759));
 for(auto &x:hh)if(all_of(O.begin(),O.end(),[&](int j){return x.a[j]==j;}))v.push_back(x);
 assert(v.size()==16);anchor=0;while(mask>>anchor&1)anchor++;
 for(auto &x:v){assert(x*x==e);for(auto&y:v)assert(x*y==y*x);
 if(!(x==e))for(int i=0;i<N;i++)if(!(mask>>i&1))assert(x.a[i]!=i);
 normal[x.a[anchor]]=x;}
 L quotient;unordered_map<U,int> seen;
 for(auto&g:hh){U b=0;for(int j:O)b=b*32+g.a[j];if(seen.emplace(b,1).second)quotient.push_back(g);}
 assert(quotient.size()*16==hsize);
 reps.reserve(N==23?39690:955080);
 for(int i=1;i<tran.size();i++)for(auto &q:quotient){T z=tran[i]*q;
 int a=0;while(a<d&&(mask>>z.a[O[a]]&1))a++;assert(a<d);
 if(z.a[O[a]]==anchor){dic.put(key(z),reps.size());reps.push_back(z);}}
 cerr<<name<<" mask="<<mask<<" |H|="<<hsize<<" cells="<<reps.size()<<endl;
 assert(reps.size()*256UL+hsize==hsize*tran.size());}
};
