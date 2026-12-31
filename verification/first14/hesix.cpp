#include "reduced.h"
int main(int argc,char**argv){
 ifstream in("hesix.cert");assert(in);
 Reduced g("Hed2",9);auto&d=g.parts.front();assert(d.r==7&&d.m==3&&d.ids.size()==6&&d.base.size()==49);
 L U,H,Tau;for(int i:d.base)U.push_back(g.v[i]);
 assert(g.span(d.base)==d.base);
 auto inside=[&](const T&x){return count(U.begin(),U.end(),x)>0;};
 auto norm=[&](const T&x){T y=inv(x);for(auto&u:U)if(!inside(x*u*y))return false;return true;};
 for(auto &x:g.v)assert(norm(x));
 for(int i:g.groups.at({0,1})){
 T h=g.sl.unrank(g.rep[0][i]);H.push_back(h);bool found=false;
 for(auto&x:Tau)if(norm(inv(x)*h)){found=true;break;}if(!found)Tau.push_back(h);}
 assert(H.size()==18&&Tau.size()==3);
 vector<I> legal(18);for(int i=0;i<18;i++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(norm(inv(Tau[a])*H[i]*Tau[b]))legal[i].push_back(3*a+b);
 // Quotient by U: literal representatives, with injective short keys on the enumerated union.
 unordered_map<uint64_t,int> mp;L reps;
 auto key=[&](const T&x){uint64_t k=0;for(int i=0;i<5;i++)k=k*2058+x[i];return k;};
 auto insert=[&](const T&x){int i=reps.size();
 auto t=mp.find(key(x));if(t!=mp.end()){assert(inside(inv(reps[t->second])*x));return t->second;}
 assert(norm(x));reps.push_back(x);for(auto &u:U)assert(mp.emplace(key(x*u),i).second);return i;};
 L vrep;for(auto&x:g.v)if(insert(x)==vrep.size())vrep.push_back(x);assert(vrep.size()==7);
 for(auto &h:H)if(norm(h))for(auto&v:vrep)insert(h*v);
 assert(reps.size()==42);for(int r:d.ids){
 T x=g.sl.unrank(g.rep[0][r]);assert(norm(x));
 for(auto &a:vrep)for(auto &b:vrep)insert(a*x*b);}
 assert(reps.size()==336);vector<I> prod(336,I(336));
 for(int i=0;i<336;i++)for(int j=0;j<336;j++){
 T x=reps[i]*reps[j];int q=mp.at(key(x));assert(inside(inv(reps[q])*x));prod[i][j]=q;}
 using Row=array<int,3>;
 vector<I> normid(9,I(18,-1));for(int k=0;k<9;k++)for(int j=0;j<18;j++)if(count(legal[j].begin(),legal[j].end(),k)){
 auto h=inv(Tau[k/3])*H[j]*Tau[k%3];int x=insert(h);assert(x<42);normid[k][j]=x;
 }
 assert(reps.size()==336);vector<I> invq(1,I(336));auto &iv=invq.front();for(int i=0;i<336;i++){iv[i]=find(prod[i].begin(),prod[i].end(),0)-prod[i].begin();assert(iv[i]<336);}
 vector<I> faces;for(int i=0;i<5;i++)for(int h:{5,(i+3)%5}){I F{i,(i+1)%5,h};sort(F.begin(),F.end());faces.push_back(F);}
 using Key=array<int,4>;
 map<Key,I> expect,seen;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
 I taken(18,-1);
 for(int&t:taken){in>>t;assert(in&&t>=0&&t<18);}
 assert(set<int>(taken.begin(),taken.end()).size()==18);
 for(int k=0;k<9;k++){Key key{i,j,k/3,k%3};I q;
 for(int l=42;l<336;l++)q.push_back(l);
 for(int idx:{2*k,2*k+1}){
 int x=normid[k][taken[idx]];assert(x>=0);for(int z=0;z<7;z++)q.push_back(prod[x][z]);}
 assert(q.size()==308&&set<int>(q.begin(),q.end()).size()==308);expect[key]=q;}
 }
 assert(expect.size()==135);
 int nt=0;
 for(auto&f:faces)for(int a=0;a<3;a++)for(int b=0;b<3;b++){
 int i=f[0],j=f[1],k=f[2],c=(a+b)%3;Key x{i,j,a,b},y{j,k,b,c},z{i,k,a,c};
 I X,Y;
 {for(int h=0;h<154;h++){int u,v;in>>u>>v;assert(in&&0<=u&&u<336&&0<=v&&v<336);X.push_back(u);Y.push_back(v);}}
 for(int h=0;h<154;h++){seen[x].push_back(X[h]);seen[y].push_back(Y[h]);seen[z].push_back(prod[X[h]][Y[h]]);}nt++;}
 for(auto&[key,q]:expect){auto&l=seen.at(key);sort(q.begin(),q.end());sort(l.begin(),l.end());assert(q==l);}
 {string s;assert(!(in>>s)&&in.eof());}cout<<"He 6 H + 54 cells OK lists="<<nt<<" triples="<<nt*154<<endl;}
