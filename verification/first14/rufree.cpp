#ifdef NDEBUG
#error enable assertions
#endif
#include "rur.h"
int main(int argc,char**argv){
 RU g;
 vector<uint16_t> idx(g.sl.n,65535);vector<T> A;A.reserve(33222);
 vector<array<int,5>> tag;for(auto&x:g.v)tag.push_back({x[0],x[1],x[2],x[3],x[4]});sort(tag.begin(),tag.end());
 int no=0,tot=0;
 for(auto&[r,v]:g.by){
 for(int i:v){
 T x=g.sl.unrank(i);assert(g.sl.rank([&](int j){return x[j];})==i);
 int n=0;for(auto&h:tag){auto &j=idx[g.sl.rank([&](int a){return x[h[a]];})];if(j==65535){j=no;n++;}else assert(j==no);}
 assert(n==r);tot+=n;no++;
 if(r==2048)A.push_back(std::move(x));}
 cout<<"r="<<r<<" count="<<v.size()<<" CPU="<<clock()/double(CLOCKS_PER_SEC)<<endl;
 }
 assert(tot==g.sl.n&&no<65535&&A.size()==33222);
 int n=A.size(),m=n/3,off=no-n;mt19937 rng(12365);
 ifstream in;I col(n),P(n);vector<I> groups(3);
 {in.open("ru.cert");for(int&i:col){in>>i;assert(in&&i>=0&&i<3);}}
 for(int i=0;i<n;i++)groups[col[i]].push_back(i);for(auto&a:groups)assert(a.size()==m);
 auto eval=[&](int x,int y,int h){return int(idx[g.sl.rank([&](int j){return A[x][g.v[h][A[y][j]]];})])-off;};
 for(int a=0;a<3;a++)for(int b=0;b<3;b++){
 int c=(a+b)%3;I sol(n,-1),h(n),pos(n,-1),X=groups[a],Y=groups[b];
 for(int i:groups[a]){in>>sol[i]>>h[i];assert(in);}
 I seen(n),used(n);
 for(int i:groups[a]){int y=sol[i];assert(y>=0&&y<n&&col[y]==b&&!seen[y]++&&h[i]>=0&&h[i]<2048);
 int z=eval(i,y,h[i]);assert(z>=0&&col[z]==c&&!used[z]++);}
 cerr<<"mask "<<a<<b<<c<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;}
 {string extra;assert(!(in>>extra)&&in.eof());}cout<<"Ru free OK seeds="<<9*m<<endl;}
