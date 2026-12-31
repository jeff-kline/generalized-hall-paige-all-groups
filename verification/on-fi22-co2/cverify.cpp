#include "cpow.h"
struct CV:CP{
 I reverseCell;
 void prepareReverse(){
  reverseCell.resize(label.size());
  T h(2300);
  for(int i=0;i<label.size();i++){
   for(int j=0;j<2300;j++)h[image(i,j)]=j;
   reverseCell[i]=rank([&](int v){return h[v];});assert(reverseCell[i]>=0);
  }
  for(int i=0;i<label.size();i++)assert(reverseCell.at(reverseCell[i])==i);
 }
 int product(int x,int y,int u){
  int z=Fast::product(x,y,u);
  assert(z>=0&&z<reverseCell.size());
  // Compute all images, invert, then rank in the opposite direction.
  T back(2300);
  for(int j=0;j<2300;j++)back[image(x,V[u][image(y,j)])]=j;
  assert(rank([&](int j){return back[j];})==reverseCell[z]);
  return z;
 }

 int n=label.size();
 I used=I(31);
 void audit(){
 assert(c.depth==3&&c.size[3]==491520&&O.size()==4&&orbit.size()==31);
 for(auto&h:H){assert(c.inside(h));for(int a:O)assert(count(O.begin(),O.end(),h[a]));}
 assert(P.size()==16);
 for(auto&x:P)assert(power(x,8)==id(2300));
 for(auto&h:H)for(auto&v:CGeo::blocks)for(int x:v)assert(index[h[x]]==index[h[v[0]]]);
 assert(V.size()==16384&&K.size()==720);
 assert(orbit[0].size()==24&&stab[0]==491520);
 U count=11796480;for(auto&entry:label)count+=16384ULL*16384/stabV[entry[0]];assert(count==c.ord);
 // Check the left and right tables directly at the generator level.
 for(int j=0;j<H.size();j++){
 auto &h=H[j];T y=inv(h);
 for(int i=0;i<n;i++){
 assert(rank([&](int a){return h[image(i,a)];})==Lft[j][i]);
 assert(rank([&](int a){return image(i,y[a]);})==Rgt[j][i]);}}
 cout<<"Co2 audit OK "<<n<<" V cells"<<endl;
 }
 void single(){
 for(auto [b,x,y,z,u]:vector<array<int,5>>{
#include "cseeds.inc"
 }){
 assert(min({x,y,z,u})>=0&&max({x,y,z})<n&&u<V.size());
 assert(type(x)==b&&type(y)==b&&type(z)==b&&product(x,y,u)==z);
 assert(dst[x]==dst[z]&&src[y]==src[z]&&!used[b]++);
 set<int> l,r;for(int i:individual[b]){l.insert(dst[i]);r.insert(src[i]);}
 int m=l.size(),k=individual[b].size()/m/m;
 assert(m==r.size()&&m*m*k==individual[b].size()&&m*k%3==0);
 assert(m*k%2==0||(k==1&&m%3==0));
 cout<<"single "<<b<<" m "<<m<<" k "<<k<<" OK"<<endl;
 }}
 void blocks(int s,I& cells){
 ifstream in("cblock"+to_string(s)+".cert");assert(in);int len;in>>len;assert(in&&len>0&&len<=50);I word(len);
 for(int&j:word){in>>j;assert(in&&j>=0&&j<H.size());}
 auto act=[&](int i,int a,int b){while(a--)for(int j:word)i=Lft[j][i];while(b--)for(int j:word)i=Rgt[j][i];return i;};
 I rep(n,-1),base,col(n,-1);ifstream off("off"+to_string(s)+".cert");assert(off);
 for(int i:cells){
 assert(act(i,3,0)==i&&act(i,0,3)==i);if(rep[i]>=0)continue;base.push_back(i);int d;off>>d;assert(off&&d>=0&&d<3);
 for(int a=0;a<3;a++)for(int b=0;b<3;b++){
 int j=act(i,a,b);assert(rep[j]<0&&type(i)==type(j));rep[j]=i;col[j]=(3+a-b+d)%3;}}
 assert(base.size()*9==cells.size());string extra;assert(!(off>>extra)&&off.eof());
 I seen(n),hit(n);
 for(int x:base){
 int i,y,z,X,Y,Z,u;in>>i>>y>>z>>X>>Y>>Z>>u;
 assert(in&&i==x&&min({X,Y,Z,u})>=0&&max({X,Y,Z})<n&&u<V.size()&&product(X,Y,u)==Z);
 for(int j=0;j<3;j++){int a;in>>a;assert(in&&a>=0&&a<100);while(a--){
 int g;in>>g;assert(in&&g>=0&&g<H.size());
 if(j==0){X=Lft[g][X];Z=Lft[g][Z];}
 if(j==1){X=Rgt[g][X];Y=Lft[g][Y];}
 if(j==2){Y=Rgt[g][Y];Z=Rgt[g][Z];}
 }}assert(X==x&&Y==y&&Z==z);
 assert((col[x]+col[y])%3==col[z]);assert(rep[y]>=0&&rep[z]>=0&&!seen[rep[y]]++&&!hit[rep[z]]++);
 }
 string junk;assert(!(in>>junk)&&in.eof());
 cout<<"blocks "<<s<<" cells "<<cells.size()<<" matches "<<base.size()<<" OK"<<endl;
 }
#include "endpoint.inc"
 void tables(){

 for(int s:{256,64,32,1,4}){
 I cells;set<int> types;int p=0;
 for(int x:layers.at(s))if(!used[type(x)]){
 cells.push_back(x);types.insert(type(x));if(!p)p=ph[type(x)];assert(p==ph[type(x)]);}
 for(int b:types)used[b]++;
 if(s==64){paired(cells);continue;}
 if(s>4){blocks(s,cells);continue;}
 ifstream in("ca"+to_string(s)+".cert");assert(in);
 I col(n,-1);vector<I> sets(3);
 for(int i:cells){in>>col[i];assert(in&&col[i]>=0&&col[i]<3);sets[col[i]].push_back(i);}
 for(auto&v:sets)assert(v.size()*3==cells.size());
 int tests=0;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++){
 I seen(n),hit(n);int d=(a+b)%3;
 for(int x:sets[a]){
 int y,z,u;
 {in>>y>>u;assert(in&&y>=0&&y<n&&u>=0&&u<V.size());z=product(x,y,u);}

 assert(y>=0&&y<n&&z>=0&&z<n&&col[y]==b&&col[z]==d&&!seen[y]++&&!hit[z]++);tests++;
 }}
 string junk;assert(!(in>>junk)&&in.eof());
 cout<<"lists "<<s<<" cells "<<cells.size()<<" trits "<<tests<<" OK"<<endl;
 }
 for(int i=1;i<31;i++)assert(used[i]==1);
 }};
int main(){CV g;g.audit();
g.prepareReverse();g.single();g.tables();}
