#ifdef NDEBUG
#error enable assertions
#endif
#include "copart.h"
int main(int argc,char**argv){
 CO g;g.part();
 auto M=g.support();unsigned tags4[]={0x2612b,0x49cc4,0x13890210,0xec700000};
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int i=0;i<32;i++)for(int j=0;j<32;j++)if((tags4[a]>>i&1)&&(tags4[b]>>j&1))assert(M[i][j]==tags4[a^b^1]);
 for(int z=0;z<32;z++){int k=0;for(unsigned a:tags4){assert(__builtin_popcount(a)==8);k+=a>>z&1;}assert(k==1);}
 cout<<"Co3 partial complete four-class table OK"<<endl;

 I idx(g.sl.n,-1);vector<T> A;A.reserve(69120);
 vector<array<int,6>> tag;for(auto&x:g.v)tag.push_back({x[0],x[1],x[2],x[3],x[4],x[5]});sort(tag.begin(),tag.end());
 int no=0,tot=0;
 for(auto&[r,v]:g.by){
 for(int i:v){
 T x=g.sl.unrank(i);assert(g.sl.rank([&](int j){return x[j];})==i);
 int n=0;for(auto&h:tag){auto &j=idx[g.sl.rank([&](int a){return x[h[a]];})];if(j<0){j=no;n++;}else assert(j==no);}
 assert(n==r);tot+=n;no++;
 if(r==2673)A.push_back(std::move(x));}
 cout<<"r="<<r<<" count="<<v.size()<<" CPU="<<clock()/double(CLOCKS_PER_SEC)<<endl;
 }
 assert(tot==g.sl.n&&no<100000&&A.size()==69120);
 int n=A.size(),m=n/12,off=no-n;mt19937 rng(12365);
 ifstream in;I col(n),P(n);vector<I> groups(12);
 {in.open("co.cert");for(int&i:col){in>>i;assert(in&&i>=0&&i<12);}}
 for(int i=0;i<n;i++)groups[col[i]].push_back(i);for(auto&a:groups)assert(a.size()==m);
 auto eval=[&](int x,int y,int h){return int(idx[g.sl.rank([&](int j){return A[x][g.v[h][A[y][j]]];})])-off;};
 for(int a=0;a<12;a++)for(int b=0;b<12;b++){
 int c=4*((a/4+b/4)%3)+((a%4)^(b%4));I sol(n,-1),h(n),pos(n,-1),X=groups[a],Y=groups[b];
 for(int i:groups[a]){in>>sol[i]>>h[i];assert(in);}
 I seen(n),used(n);
 for(int i:groups[a]){int y=sol[i];assert(y>=0&&y<n&&col[y]==b&&!seen[y]++&&h[i]>=0&&h[i]<2673);
 int z=eval(i,y,h[i]);assert(z>=0&&col[z]==c&&!used[z]++);}
 if(b==11)cerr<<"mask "<<a<<b<<c<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;}
 {string extra;assert(!(in>>extra)&&in.eof());}cout<<"Co3 free OK seeds="<<144*m<<endl;}
