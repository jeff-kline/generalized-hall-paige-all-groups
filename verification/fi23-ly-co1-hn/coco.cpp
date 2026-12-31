#include "cax.h"
struct DS{
 I id;DS(int n):id(n,-1){}
 int f(int i){return id[i]<0?i:id[i]=f(id[i]);}
 bool join(int i,int j){i=f(i);j=f(j);if(i==j)return false;if(id[i]>id[j])swap(i,j);id[i]+=id[j];id[j]=i;return true;}
};
int main(){
 auto A=getA();assert(A!=one&&A*A*A==one);
 for(auto&h:H)assert(axis(conj(A,h))==A);
 assert(!commute(A,H[0]));
 M B{},x{},w{},C{};
 for(int i=0;i<200;i++){
 x=walk(G);B=axis(conj(A,x));if(B!=A&&commute(A,B))break;}
 assert(B!=A&&commute(A,B));
 L v=orbit(B,H,22881);assert(v.size()==22880);
 unordered_map<M,int,hashM> ix;
 for(int i=0;i<v.size();i++){assert(commute(v[i],A)&&v[i]!=A);ix.emplace(v[i],i);}
 assert(ix.size()==v.size());
 for(int i=0;i<500;i++){
 auto h=walk(H);int n=order(h);if(n%2)continue;w=pw(h,n/2);
 C=axis(conj(B,w));if(C!=B&&ix.count(axis(conj(C,inv(x)))))break;}
 assert(C!=B&&commute(B,C)&&order(w)==2&&axis(conj(B,w))==C&&ix.count(axis(conj(C,inv(x)))));
 vector<I> perm;
 for(auto&h:H){I pi;auto t=inv(h);for(auto&b:v)pi.push_back(ix.at(axis(t*b*h)));perm.push_back(pi);}
 DS ds(v.size());vector<pair<int,int>> q;
 auto edge=[&](int i,int j){if(ds.join(i,j))q.emplace_back(i,j);};
 edge(0,ix.at(C));
 for(int i=0;i<q.size();i++){auto [a,b]=q[i];for(auto&p:perm)edge(p[a],p[b]);}
 assert(q.size()+1==v.size());
 cout<<"Co1 axis normality, inversion, commuting orbit and connected paired orbital: "<<v.size()<<endl;
 auto a=walk(G);a=walk(G);auto D=axis(conj(A,a));assert(!commute(A,D));auto u=orbit(D,H,405406);assert(u.size()>405405);
 cout<<"Noncommuting witness with at least "<<u.size()<<" conjugate axes under H"<<endl;
}
