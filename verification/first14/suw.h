#include "sur.h"
using Six=array<uint16_t,6>;
struct Shash{size_t operator()(const Six&x)const{U k=0;for(int a:x)k=k*1879+a;return k;}};
struct SU:RU{
 L w;Six O{192,1311,1310,863,565,789};T t,ti;
 vector<I> norm;I big;map<int,I> types;
 unordered_map<Six,int,Shash> keys;I ords;
 bool in(T x)const{for(auto&l:c.layers){int i=l.idx[x[l.b]];if(i<0)return false;x=l.back[i]*x;}return x==id(1782);}
 Six canon(Six x,int *cnt=nullptr)const{
 int j=0;for(int i=1;i<6;i++)if(norm[x[i]].size()<norm[x[j]].size())j=i;
 int first=-1,n=0;Six z{};
 for(int q:norm[x[j]]){
 auto &h=w[q];if(first>=0&&h[x[0]]>z[0])continue;
 Six y;for(int i=0;i<6;i++)y[i]=h[x[i]];
 if(first<0||y<z){first=q;z=y;n=1;}else if(y==z)n++;}
 if(cnt)*cnt=n;return z;}
 SU():norm(1782){
 for(auto&x:v){assert(in(x));for(int a:O)assert(x[a]==a);}
 for(auto&x:evalword("Suzd2",8))if(!in(x))t=x;assert(t.size());ti=inv(t);
 for(auto&x:v){T y=t*x*ti;assert(v[vid.at(k([&](int a){return y[a];}))]==y);}
 auto tr=O;sort(tr.begin(),tr.end());auto permutes=[&](const T&x){auto p=O;for(auto&a:p)a=x[a];sort(p.begin(),p.end());return p==tr;};assert(permutes(t));
 for(auto&h:H){assert(permutes(h));if(all_of(O.begin(),O.end(),[&](int a){return h[a]==a;}))for(auto &x:v)w.push_back(h*x);}
 assert(w.size()==3072);
 for(int i=0;i<1782;i++){int m=1782;for(int j=0;j<w.size();j++){int a=w[j][i];if(a<m){m=a;norm[i].clear();}if(a==m)norm[i].push_back(j);}}
 int total=0;
 for(int i:by.at(1024)){
 T x=sl.unrank(i);Six p=O;for(auto&a:p)a=x[a];int n=0;auto key=canon(p,&n);assert(n==1||n==3);
 if(keys.emplace(key,ords.size()).second){types[n].push_back(ords.size());ords.push_back(i);total+=9/n;}
 }
 for(auto&[n,z]:types)cerr<<"stab="<<n<<" cells "<<z.size()<<"\n";cerr<<"total="<<total<<" cpu="<<clock()/double(CLOCKS_PER_SEC)<<endl;}
};
