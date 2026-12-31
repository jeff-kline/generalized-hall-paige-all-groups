#ifdef NDEBUG
#error enable assertions
#endif
#include "rur.h"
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
int main(){
 RU g;g.geom();assert(g.phi.size()==8&&g.blocks.size()==5);
 for(int i=0;i<2048;i++){int x=i;for(int j=0;j<4;j++)x=g.mul[x][x];assert(!x);}
 for(auto &b:g.blocks){
 int n=b.prototype.size();L A;unordered_map<int,int> idx;
 for(int i=0;i<n;i++){T x=g.sl.unrank(b.prototype[i]);A.push_back(x);for(auto&v:g.v){int k=g.sl.rank([&](int j){return x[v[j]];});idx.emplace(k,i);}}
 assert(idx.size()==n*b.r);Mask Z(n,vector<unsigned>(n));
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(auto &h:g.v){
 int t=g.sl.rank([&](int a){return A[i][h[A[j][a]]];});auto q=idx.find(t);
 if(q!=idx.end())Z[i][j]|=1u<<q->second;}
 if(b.r==16){assert(n==6&&b.m==7);masks(Z,{0,1,3,2,5,4},6,false);}
 else if(b.r==256){assert(n==9&&b.m==7);masks(Z,{0,0,1,1,0,2,1,2,2},3,false);}
 else if(b.r==512&&n==21){assert(b.m==8);masks(Z,{0,1,2,1,2,1,0,1,0,2,0,2,1,2,1,2,1,2,0,0,0},3,false);}
 else if(b.r==512&&n==6){assert(b.m==7);masks(Z,{0,0,1,1,2,2},3,false);}
 else{assert(b.r==1024&&n==5&&b.m==21);assert(match(Z,31,31,31));}
 cout<<"Ru r="<<b.r<<" m="<<b.m<<" size="<<n<<" OK"<<endl;
 }}
