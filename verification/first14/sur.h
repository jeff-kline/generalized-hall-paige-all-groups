#include "compact.h"
struct RU{
 L v,H;Chain c;Slots sl;map<int,I> by;I iv,phi,gens;vector<I> mul;
 using projection=pair<I,I>;
 map<I,I> vo,ho;map<I,int> obj;
 unordered_map<U,int> vid;
 template<class F>U k(F f)const{U z=0;for(int i:{0,1,2,3,4,8})z=z*1782+f(i);return z;}
 I closure(I x){sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end());I seen(1024),q{0};seen[0]=1;
 for(int i=0;i<q.size();i++)for(int h:x){int y=mul[q[i]][h];if(!seen[y]){seen[y]=1;q.push_back(y);}}sort(q.begin(),q.end());return q;}
 I act(const I&a,const T&x)const{I b;T y=inv(x);
 for(int j:a)b.push_back(vid.at(k([&](int i){return x[v[j][y[i]]];})));sort(b.begin(),b.end());return b;}
 I orbit(I a){
 if(vo.count(a))return vo.at(a);set<I> q;for(int i=0;i<v.size();i++){
 I b;for(int j:a)b.push_back(mul[mul[i][j]][iv[i]]);sort(b.begin(),b.end());q.insert(b);}
 for(auto&b:q)vo[b]=*q.begin();return *q.begin();}
 I edge(T&x){I a;T y=inv(x);
 for(int i=0;i<v.size();i++){auto it=vid.find(k([&](int j){return x[v[i][y[j]]];}));if(it!=vid.end()&&x*v[i]*y==v[it->second])a.push_back(i);}
 return orbit(a);}

 RU():v(pcore("Suzd2",8,2,1024)),c(evalword("Suzd2",1),448345497600ULL),sl(c,v),iv(v.size()),mul(v.size(),I(v.size())){
 ifstream in("suz.rank");int r,n;long cnt=0;while(in>>r>>n){cnt+=r*n;by[r].resize(n);for(int &i:by[r]){in>>i;assert(in&&i>=0&&i<sl.n);}}
 assert(cnt==sl.n&&by.at(1).size()==1080);
 for(int i:by[1])H.push_back(sl.unrank(i));
 for(int i=0;i<v.size();i++)assert(vid.emplace(k([&](int j){return v[i][j];}),i).second);
 I sq;for(int i=0;i<v.size();i++){for(int j=0;j<v.size();j++){
 int h=vid.at(k([&](int a){return v[i][v[j][a]];}));mul[i][j]=h;if(!h)iv[i]=j;}
 sq.push_back(mul[i][i]);}
 phi=closure(sq);cerr<<"phi="<<phi.size()<<"\n";
 I a{0};for(int i=1;i<v.size();i++)if(!count(a.begin(),a.end(),i)){gens.push_back(i);a=closure(gens);}}
 struct Block{int r,m;I base,prototype;};
 vector<Block>blocks;
 void geom(){
 for(auto&[r,ids]:by)if(r!=1&&r!=1024){
 map<projection,I> P;set<I> seen;int dim=1024;
 for(int i:ids){auto x=sl.unrank(i),y=inv(x);I a=edge(y),b=edge(x);
 assert(a.size()*r==1024&&b.size()==a.size());P[{a,b}].push_back(i);seen.insert(a);seen.insert(b);
 a.insert(a.end(),phi.begin(),phi.end());dim=min(dim,1024/(int)closure(a).size());}
 assert(dim>=4);
 cerr<<"r="<<r<<" count="<<ids.size()<<" objects="<<seen.size()<<" pairs="<<P.size()<<" quotient>="<<dim<<" CPU="<<clock()/double(CLOCKS_PER_SEC)<<endl;
 int total=0;while(!seen.empty()){
 I a=*seen.begin();set<I> O;for(auto&h:H)O.insert(orbit(act(a,h)));for(auto&b:O)assert(seen.erase(b)==1);
 map<int,int> dist;for(auto&b:O)for(auto&d:O){int z=P[{b,d}].size();dist[z]++;total+=z;}
 cerr<<"orbit "<<O.size()<<" dist";for(auto&[l,m]:dist)cerr<<" "<<l<<":"<<m;cerr<<"\n";
 
 assert(dist.size()==1&&dist.begin()->first>0);blocks.push_back({r,int(O.size()),a,P[{a,a}]});}
 assert(total==ids.size());cerr<<"total same orbit "<<total<<endl;
 }
 }
};
