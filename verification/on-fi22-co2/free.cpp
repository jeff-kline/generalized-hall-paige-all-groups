#include "w.h"
int main(){
 W g;
 int n=g.qrep.size();
 g.t=pw(g.t,3);
 assert(g.t*g.t==id()&&g.t[g.p]==g.q);
 assert(g.ind.size()==244596&&g.iv.size()==822);
 assert(8232ULL+288ULL*16807+96ULL*2401+244596ULL*1372*1372+3288ULL*343*343==order);
 I act(n,-1),col(n,-1);
 L G(3);
 string junk;
 ifstream f("reg.col");
 for(int&i:col){f>>i;assert(f);}
 assert(!(f>>junk)&&f.eof());
 for(int i:g.iv)assert(col[i]==-1);
 for(int i:g.ind){
  auto r=[&](int j){return g.t[g.point(i,g.t[j])];};
  int k=g.code(r(g.p),r(g.q),r(g.r));assert(k>=0);
  act[i]=g.F[k];assert(act[i]>=0&&act[i]<n);
  assert(col[i]>=0&&col[i]<3&&col[i]==col[act[i]]);
  G[col[i]].push_back(i);
 }
 for(int i:g.ind)assert(act[act[i]]==i);
 I reverse(n,-1);
 for(int i:g.ind){
  int key=g.code(g.minus(i,g.p),g.minus(i,g.q),g.minus(i,g.r));
  assert(key>=0);reverse[i]=g.F.at(key);assert(col.at(reverse[i])>=0);
 }
 for(int i:g.ind)assert(reverse.at(reverse[i])==i);

 for(auto&l:G){sort(l.begin(),l.end());assert(l.size()==81532);}
 for(int mask=0;mask<9;mask++){
  int a=mask/3,b=mask%3,c=(a+b)%3;
  ifstream in("reg"+to_string(mask)+".cert");
  I see(n),got(n);
  for(int x:G[a]){
   int y,u;in>>y>>u;
   assert(in&&y>=0&&y<n&&col[y]==b&&!see[y]++&&u>=0&&u<g.N&&count(g.K.begin(),g.K.end(),g.mod[u]));
   int k=g.calc(x,y,u,0);assert(k>=0);
   int z=g.F[k];assert(z>=0&&z<n&&col[z]==c&&!got[z]++);
   auto back=[&](int j){return g.minus(y,g.act(g.in[u],g.minus(x,j)));};
   int opposite=g.code(back(g.p),back(g.q),back(g.r));
   assert(opposite>=0&&g.F.at(opposite)==reverse[z]);

  }
  assert(!(in>>junk)&&in.eof());
  cout<<"free "<<a<<" "<<b<<" "<<c<<" OK "<<G[a].size()<<" seeds"<<endl;
 }
}
