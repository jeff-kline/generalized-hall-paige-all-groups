#include "w.h"
int main(){
 W g;g.parts();int n=g.labels.size();assert(n==384);
 I reverse(n);
 for(int i=0;i<n;i++){
  int k=g.qrep.size();g.qrep.push_back(g.labels[i]);
  auto v=g.rank(g.minus(k,g.p),g.minus(k,g.q),g.minus(k,g.r));
  reverse[i]=g.idx.at(v);g.qrep.resize(k);
 }
 for(int i=0;i<n;i++)assert(reverse.at(reverse[i])==i);

 for(int b:{0,1}){
 ifstream in(b?"big12.cert":"minor12.cert");
 auto large=[&](int i){return (g.mass[g.labels[i%384][0]]%49==0);};
 I colors(768);
 for(int&x:colors){in>>x;assert(in&&x>=0&&x<12);}
 for(int t:{0,384})for(int c=0;c<12;c++){
 int size=0;for(int i=t;i<t+384;i++)if(large(i)==b&&colors[i]==c)size++;
 assert(size==(b?24:8));}
 int total=0;
 for(int r=0;r<4;r++)for(int a=0;a<12;a++)for(int b0=0;b0<12;b0++){
 int c=4*((a/4+b0/4)%3)+((a^b0)%4);
 int R,A,B,C;in>>R>>A>>B>>C;assert(in&&R==r&&A==a&&B==b0&&C==c);
 I used(3*384);
 for(int i=0;i<(b?24:8);i++){
 int x,y,z,h;in>>x>>y>>z>>h;assert(in&&h>=0&&h<g.N&&g.mod[h]==0);
 for(int j:{x,y,z})assert(j>=0&&j<384&&large(j)==b);
 assert(!used[x]++&&!used[y+384]++&&!used[z+768]++);
 int left=r/2,right=r%2;
 assert(colors[x+384*left]==a&&colors[y+384*right]==b0&&colors[z+384*(left^right)]==c);
 int p=g.qrep.size();g.qrep.push_back(g.labels[x]);g.qrep.push_back(g.labels[y]);
 auto eval=[&](int j){
 if(left)j=right?g.t[j]:g.ti[j];
 j=g.point(p+1,j);if(left)j=g.t[j];
 return g.point(p,g.act(h,j));};
 auto back=[&](int j){
  j=g.act(g.in[h],g.minus(p,j));
  if(left)j=g.ti[j];
  j=g.minus(p+1,j);
  if(left)j=right?g.ti[j]:g.t[j];
  return j;
 };
 assert(g.idx.at(g.rank(back(g.p),back(g.q),back(g.r)))==reverse[z]);

 auto v=g.rank(eval(g.p),eval(g.q),eval(g.r));assert(g.idx.at(v)==z);total++;g.qrep.resize(p);
 }}
 string junk;assert(!(in>>junk)&&in.eof());
 cout<<"intersection "<<(b?7:49)<<" passed 576 lists, "<<total<<" products"<<endl;
 }
}
