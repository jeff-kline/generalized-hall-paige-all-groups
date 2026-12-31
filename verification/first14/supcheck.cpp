#ifdef NDEBUG
#error require assertions
#endif
#include "suw.h"
using Mask=vector<vector<unsigned>>;
bool match(const Mask&z,unsigned X,unsigned Y,unsigned Z){
 if(!X)return !Y&&!Z;
 int i=__builtin_ctz(X);
 for(unsigned s=Y;s;s&=s-1){
 int j=__builtin_ctz(s);
 for(unsigned t=z[i][j]&Z;t;t&=t-1)if(match(z,X&(X-1),Y^(s&-s),Z^(t&-t)))return true;}
 return false;}
void masks(const Mask&z,I col,int k,bool all){
 vector<unsigned> bit(k);for(int i=0;i<col.size();i++)bit[col[i]]|=1u<<i;
 for(int a=0;a<k;a++)assert(__builtin_popcount(bit[a])*k==col.size());
 for(int a=0;a<k;a++)for(int b=0;b<k;b++)for(int c=0;c<k;c++)if(all||c==(a+b)%k)assert(match(z,bit[a],bit[b],bit[c]));}
int main(int argc,char**argv){
 ifstream in;in.open("sup.cert");
 SU g;g.geom();assert(g.blocks.size()==3&&g.phi.size()==16);
 for(int j=0;j<1024;j++){int x=j;for(int i=0;i<5;i++)x=g.mul[x][x];assert(!x);}
 // exact set stabilizer by a separate orbit walk
 auto gen=evalword("Suzd2",1);Six p=g.O;sort(p.begin(),p.end());vector<Six> queue{p};unordered_map<Six,int,Shash> all;all.emplace(p,0);
 for(int i=0;i<queue.size();i++)for(auto&x:gen){Six z=queue[i];for(auto &a:z)a=x[a];sort(z.begin(),z.end());if(all.emplace(z,1).second)queue.push_back(z);}
 assert(queue.size()==405405);
 vector<bool> seen(g.sl.n);
 long mass=0;
 for(auto&[r,v]:g.by)if(r<1024){
 for(int a:v){auto x=g.sl.unrank(a);I y;for(auto&u:g.v)y.push_back(g.sl.rank([&](int j){return x[u[j]];}));
 sort(y.begin(),y.end());y.erase(unique(y.begin(),y.end()),y.end());assert(y.size()==r);for(int i:y){assert(!seen[i]);seen[i]=true;}mass+=r;}
 }
 assert(g.types.size()==2&&g.types[1].size()==40500&&g.types[3].size()==19620);
 assert(mass+1024L*(9*40500+3*19620)==g.sl.n);cout<<"Suz full mass OK "<<mass<<" + W layers"<<endl;
 mt19937 rng(2214);
 for(auto&b:g.blocks){
 int n=b.prototype.size();assert(b.m%3==0);T l;
 for(auto&h:g.H)if(g.orbit(g.act(b.base,h*g.t))==b.base){l=h*g.t;break;}
 assert(l.size());T li=inv(l);
 L A;unordered_map<int,int> idx;for(int i=0;i<n;i++){
 T x=g.sl.unrank(b.prototype[i]);A.push_back(x);
 for(auto&v:g.v){int k=g.sl.rank([&](int j){return x[v[j]];});idx.emplace(k,i);}}
 assert(idx.size()==n*b.r);
 for(int r=0;r<3;r++){
 L B;for(auto&x:A)B.push_back(r?l*x*(r==1?li:l):x);
 auto eval=[&](int x,int y,int h){int z=g.sl.rank([&](int a){return A[x][g.v[h][B[y][a]]];});auto it=idx.find(z);return it==idx.end()?-1:it->second;};
 if(n==18){
 Mask Z(n,vector<unsigned>(n));
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int l=0;l<1024;l++){int q=eval(i,j,l);if(q>=0)Z[i][j]|=1u<<q;}
 if(b.r==16)masks(Z,{1,0,1,0,0,1,0,1,1,0,0,1,1,1,0,0,0,1},2,false);
 else {assert(b.r==128);assert(match(Z,262143,262143,262143));}
 cout<<"Suz r="<<b.r<<" m="<<b.m<<" prototype="<<n<<" type="<<r<<" OK"<<endl;continue;}
 assert(b.r==256&&n==405);
 I sol(n)
,h(n),X(n),Y(n),pos(n,-1);iota(X.begin(),X.end(),0);Y=X;
 for(int i=0;i<n;i++){in>>sol[i]>>h[i];assert(in);}
 I U(n),Z(n);
 for(int i=0;i<n;i++){int j=sol[i];assert(j>=0&&j<n&&h[i]>=0&&h[i]<1024&&!U[j]++);int z=eval(i,j,h[i]);assert(z>=0&&!Z[z]++);}
 cout<<"Suz r="<<b.r<<" m="<<b.m<<" prototype="<<n<<" type="<<r<<" OK"<<endl;
 }}
 {string extra;assert(!(in>>extra)&&in.eof());}}
