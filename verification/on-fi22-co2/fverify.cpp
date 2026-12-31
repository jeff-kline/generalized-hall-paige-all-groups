#include "fp.h"
struct Verify:FP{
 I reverseCell;
 void prepareReverse(){
  reverseCell.resize(idx.size());
  T h(3510);
  for(int i=0;i<idx.size();i++){
   for(int j=0;j<3510;j++)h[image(i,j)]=j;
   reverseCell[i]=locate([&](int v){return h[v];});assert(reverseCell[i]>=0);
  }
  for(int i=0;i<idx.size();i++)assert(reverseCell.at(reverseCell[i])==i);
 }
 int product(int x,int y,int u){
  int z=FT::product(x,y,u);
  assert(z>=0&&z<reverseCell.size());
  // Compute all images, invert, then rank in the opposite direction.
  T back(3510);
  for(int j=0;j<3510;j++)back[image(x,group[u][image(y,j)])]=j;
  assert(locate([&](int j){return back[j];})==reverseCell[z]);
  return z;
 }

 void audit(){
 assert(depthOK());
 assert(!c.inside(t)&&O.size()==6&&orbitlist(H)[1].size()==48);
 U covered=17694720;
 for(auto&h:H)assert(c.inside(h));
 assert(O0.size()==3);L generators=H;generators.push_back(t);
 set<T> perms;L perm;
 for(auto&h:generators){
 I p(3,-1);for(int i=0;i<n;i++)if(mark[i]>=0){int b=mark[h[i]];assert(b>=0);int&v=p.at(mark[i]);if(v<0)v=b;assert(v==b);}
 assert(set<int>(p.begin(),p.end()).size()==3);
 T v;for(int i:O){int j=outer(h[i]);assert(j<6);v.push_back(j);}perm.push_back(v);}
 perm.pop_back();auto a=close(perm,720);assert(a.size()==360);
 for(auto&v:a)perms.insert(v);
 for(auto&v:H){auto y=t*v*inv(t);assert(c.inside(y));T p;for(int i:O)p.push_back(outer(y[i]));assert(perms.count(p));}
 auto tt=t*t;assert(c.inside(tt,c.depth)&&sign(tt[O0[0]],tt[O0[1]])==0);
 assert(stab.size()==66510&&orbit[0].size()==360&&stab[0]==49152);
 L sq;set<T> seen;for(int i=0;i<N;i++)if(q[i]==0){
 auto v=group[i]*group[i];if(seen.insert(v).second)sq.push_back(v);}
 auto P=close(sq,32);assert(P.size()==32);for(auto&x:P)assert(power(x,8)==id(n));
 for(int b=1;b<22;b++){
 int i=orbit[b][0];auto x=reps[i],back=inv(x);map<pair<int,int>,int> im;int size=0,l=0,r=0,p=0,tot=0;
 set<pair<int,int>> signs;
 for(int j=0;j<N;j++){
 auto&v=group[j];bool ok=true;for(int a:O)if(v[x[a]]!=x[a]){ok=false;break;}if(!ok)continue;
 I pi;for(int a:O0)pi.push_back(mark.at(back.at(v.at(x.at(a)))));int h=ids.at(pi);im[{q[j],h}]++;tot++;
 signs.insert({sig[q[j]],sig[h]});if(q[j]||h)continue;
 auto w=back*v*x;bool f=count(P.begin(),P.end(),v),g=count(P.begin(),P.end(),w);
 size++;l+=f;r+=g;p+=f&&g;}
 assert(tot==stab[i]);for(auto&v:im)assert(v.second==size);
 int k=kind[b],s=signs.size();
 if(k==2)assert(s==2&&signs.count({1,1}));else if(s==1)assert(tot==1);else assert(s==4);
 int residual=tot/(k==2?2:s==1?1:4);
 U scale=s==1?49152:24576;covered+=U(byid[b].size())*scale*scale/residual;
 if(residual!=size){
 assert(residual==3*size);for(auto [a,d]:im)if(!sig[a.first]&&!sig[a.second])assert((a.first==0)==(a.second==0));}
 int step=mode[b];
 map<int,int> sizes{{1,64},{2,256},{3,2},{4,8},{5,1},{6,1},{8,1},{9,2},{12,8},{14,1},{15,4},{19,16}};
 assert(sizes.at(step)==size&&l>=size/16&&r>=size/16&&l<=16*p&&r<=16*p);
 assert(p==(b==1||b==2?4:b==3||b==4?2:1));
 if(b==2||b==21)assert(l==16&&r==16);
 for(int j:byid[b])assert(type(flip[j])==b);
 cout<<"orbit "<<b<<" base "<<tot<<" sign "<<s<<" residual "<<residual<<" V "<<size<<" P-left "<<l<<" P-right "<<r<<" P "<<p<<endl;
 if(b==21)assert(covered==c.ord);
 }
 }
 bool depthOK(){return n==3510&&c.size[c.depth]==49152&&c.depth==4&&t.size()==3510;}
 void checkPartition(){U count=17694720;for(int j=0;j<idx.size();j++){int i=idx[j];int w=kind[cl[i]];count+=49152ULL*49152/stab[i]/w;}assert(count==c.ord);}
 void one(){
 for(auto [b,i,h]:vector<array<int,3>>{{1,74795,44835},{3,82076,46983},{4,55856,42048},{9,86543,2003},{10,41307,14575},{14,95226,31835},{15,74786,12224},{19,35334,5401}}){
 assert(type(i)==b&&!sig[q[h]]&&product(i,i,h)==i);
 set<int> left,right;for(int j:byid[b]){left.insert(dst[j]);right.insert(src[j]);}
 int m=left.size(),k=byid[b].size()/m/m;assert(right.size()==m&&byid[b].size()==m*m*k&&m*k%6==0);
 cout<<"single seed "<<b<<" objects "<<m<<" group "<<k<<" OK"<<endl;
 }}
 void tables(){
 for(int m:{2,5,6,8,12}){
 auto&G=layers[m];int n=idx.size();bool mix=m==12;
 ifstream in(mix?"twelve.cert":"f"+to_string(m)+".cert");assert(in);
 I col(n,-1);vector<I> sets(3);
 for(int i:G){if(mix){int j;in>>j;assert(in&&i==j);}in>>col[i];assert(in&&col[i]>=0&&col[i]<3);sets[col[i]].push_back(i);}
 for(int i:G)assert(col[i]==col[flip[i]]);for(auto&v:sets)assert(v.size()*3==G.size());
 int tests=0;map<int,int> ms;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++){
 I used(n),hit(n);int d=(a+b)%3;
 for(int x:sets[a]){
 int y,z,u;
 if(!mix){in>>y>>u;assert(in&&y>=0&&y<n&&u>=0&&u<shift.size());z=product(x,y,shift[u]);}
 else{int i,X,Y,Z;in>>i>>y>>z>>X>>Y>>Z>>u;assert(in&&i==x&&min({X,Y,Z,u})>=0&&max({X,Y,Z})<n&&u<shift.size()&&product(X,Y,shift[u])==Z);
 for(int j=0;j<3;j++){int len;in>>len;assert(in&&len>=0&&len<100);while(len--){
 int g;in>>g;assert(in&&g>=0&&g<H.size());
 if(j==0){X=Lft[g][X];Z=Lft[g][Z];}
 if(j==1){X=Rgt[g][X];Y=Lft[g][Y];}
 if(j==2){Y=Rgt[g][Y];Z=Rgt[g][Z];}
 }}assert(X==x&&Y==y&&Z==z);}
 assert(y>=0&&y<n&&z>=0&&z<n&&col[y]==b&&col[z]==d&&!used[y]++&&!hit[z]++);tests++;
 if(m==2)assert((type(x)==21)+(type(y)==21)+(type(z)==21)<=1);if(m==2)ms[(type(x)==21)+(type(y)==21)+(type(z)==21)]++;
 }}
 string junk;assert(!(in>>junk)&&in.eof());
 cout<<"lists "<<m<<" trits "<<tests<<" OK";for(auto [a,b]:ms)cout<<" "<<a<<"/"<<b;cout<<endl;
 }}
};
int main(){Verify g;g.audit();
g.prepareReverse();g.checkPartition();g.one();g.tables();}
