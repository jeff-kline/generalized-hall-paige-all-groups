#include "cg.h"
struct Fast:CGeo{
 using A=array<int,3>;vector<A> label;vector<I> record;I stabV,mark,code,ph,maps;L P;
 vector<I> relation;
 template<class F>int readK(F fn){
 int a=0;for(int t:mark)a=29*a+index[fn(t)];int i=code[a];assert(i>=0);return i;}
 template<class F>A split(F fn){
 array<const uint16_t*,32> h;int j=tree.locate(fn,h);
 auto strip=[&](int x){for(int i=0;i<c.depth;i++)x=h[i][x];return x;};
 int a=readK([&](int x){return rep[j][strip(x)];}),b=readK([&](int x){return strip(fn(x));});
 return {j,invK[a],b};}
 template<class F>int rank(F fn){
 auto [j,a,b]=split(fn);return cl[j]?record[cl[j]][m(a,UL[j])*720+m(UR[j],b)]:-1;}
 int image(int i,int t){auto [b,l,u]=label[i];return K[l][rep[orbit[b][0]][K[u][t]]];}
 int product(int x,int y,int u){return rank([&](int a){return image(x,V[u][image(y,a)]);});}
 map<int,I> layers;vector<I> individual;
 Fast(){
 assert(blocks.size()==29);
 int len=1;for(int j=0;j<5;j++){
 int best=0,a=-1;
 for(int i=0;i<29;i++){set<I> v;
 for(auto&x:K){I w;for(int t:mark)w.push_back(index[x[t]]);w.push_back(index[x[blocks[i][0]]]);v.insert(w);}
 if(v.size()>best){best=v.size();a=blocks[i][0];}}
 mark.push_back(a);len*=29;if(best==720)break;}
 assert(len<21000000);code.assign(len,-1);
 for(int i=0;i<K.size();i++){int a=0;for(int t:mark)a=29*a+index[K[i][t]];assert(code[a]<0);code[a]=i;}
 cerr<<"marks "<<mark.size()<<endl;
 set<T> sq;for(auto&v:V)sq.insert(v*v);L gg(sq.begin(),sq.end());P=close(gg,256);
 cerr<<"P "<<P.size()<<endl;assert(P.size());
 set<T> PP(P.begin(),P.end());
 UL.assign(stab.size(),-1);UR=UL;
 record.resize(orbit.size());individual.resize(orbit.size());stabV.resize(orbit.size());ph=stabV;
 for(int b=1;b<orbit.size();b++){
 int j=orbit[b][0];UL[j]=UR[j]=0;I todo{j};auto&x=rep[j];T xb=inv(x);
 int nv=0,l=0,r=0,p=0;
 for(auto&v:V){
 bool good=true;for(int z:O)if(find(O.begin(),O.end(),xb[v[x[z]]])==O.end())good=false;
 if(!good)continue;
 T w=xb*v*x;
 if(k(w))continue;
 nv++;int a=PP.count(v),c=PP.count(w);l+=a;r+=c;p+=a*c;}
 assert(nv&&p>0&&l*64>=nv&&r*64>=nv&&l<=16*p&&r<=16*p);stabV[b]=nv;ph[b]=p;
 vector<pair<int,int>> R{{0,0}},gen;set<pair<int,int>> have{{0,0}};
 int wanted=stab[j]*576/ (orbit[b].size()*nv);
 assert(wanted*orbit[b].size()*nv==stab[j]*576);
 auto add=[&](int a,int u){
 if(have.count({a,u}))return;
 gen.push_back({a,u});
 for(int j=0;j<R.size();j++)for(auto [t,z]:gen){
 pair<int,int> y{m(R[j].first,t),m(R[j].second,z)};
 if(have.insert(y).second)R.push_back(y);}
 assert(R.size()<=wanted);};
 for(int i=0;i<todo.size();i++)for(auto&h:H)for(int left:{0,1}){
 int w=todo[i];T g=left?h*rep[w]:rep[w]*h;
 auto [z,a,u]=split([&](int p){return g[p];});
 int y=m(invK[a],left?m(k(h),UL[w]):UL[w]);
 int t=m(left?UR[w]:m(UR[w],k(h)),invK[u]);
 if(UL[z]<0){UL[z]=y;UR[z]=t;todo.push_back(z);}
 else add(m(invK[UL[z]],y),m(UR[z],invK[t]));
 }
 for(int i=0;i<491520&&R.size()<wanted;i++){
 bool f=true;for(int a:O)if(eval(i,x[a])!=x[a]){f=false;break;}
 if(f){auto h=full(i);add(k(h),k(xb*h*x));}}
 cerr<<b<<" stab "<<nv<<" phi "<<l<<","<<r<<","<<p<<" got "<<R.size()<<" want "<<wanted<<" ";
 assert(todo.size()==orbit[b].size()&&R.size()==wanted);
 I&rec=record[b];rec.assign(720*720,-1);
 for(int i=0;i<720;i++)for(int a=0;a<720;a++)if(rec[720*i+a]<0){
 int v=label.size();label.push_back({b,i,a});layers[nv].push_back(v);individual[b].push_back(v);
 for(auto [s,t]:R){auto&z=rec[m(i,s)*720+m(invK[t],a)];assert(z<0);z=v;}
 }
 cerr<<"cells "<<individual[b].size()<<" cpu "<<clock()/1e6<<endl;
 }
 for(int i=0;i<label.size();i++)assert(rank([&](int a){return image(i,a);})==i);
 for(auto&[s,v]:layers)cerr<<s<<":"<<v.size()<<" ";cerr<<endl;
 }
};
