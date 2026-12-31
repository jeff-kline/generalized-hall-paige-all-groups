#include "special.h"
int main(){
 Special g;
 int n=g.target.size();
 auto back=[&](int i,int j){
  return g.act(g.in[g.rights[i]],g.S.back(g.rep[g.xid[i]],g.act(g.in[g.lefts[i]],j)));
 };
 auto reverseCell=[&](auto fn){
  int k=g.code(fn(g.p),fn(g.q),fn(g.r));assert(k>=0);
  int i=g.lookup.at(4*g.F.at(k)+g.tag.at(k));assert(i>=0&&i<n);return i;
 };
 I reverse(n);
 for(int i=0;i<n;i++)reverse[i]=reverseCell([&](int j){return back(i,j);});
 for(int i=0;i<n;i++)assert(reverse[reverse[i]]==i);

 for(int k:{2,6}){
  I col(n);L sets(k);
  ifstream f("special"+to_string(k)+".cert");
  for(int&i:col){f>>i;assert(f&&i>=0&&i<k);}
  for(int i=0;i<n;i++)sets[col[i]].push_back(i);
  for(auto&v:sets)assert(v.size()==n/k);
  int lists=0,tot=0;
  for(int mode=0;mode<(k==2?1:3);mode++)
  for(int a=0;a<k;a++)for(int b=0;b<k;b++)for(int d=0;d<k;d++){
   if(k==6&&d!=3*((a/3)^(b/3))+(a+b)%3)continue;
   I see(n),got(n);
   for(int x:sets[a]){
    int y,u;f>>y>>u;
    assert(f&&y>=0&&y<n&&col[y]==b&&!see[y]++&&u>=0&&u<7);
    int z=g.eval(x,y,u,mode);assert(z>=0&&z<n&&col[z]==d&&!got[z]++);tot++;
    auto backwards=[&](int j){
     j=g.act(g.in[g.cent[u]],back(x,j));
     if(mode)j=g.ti[j];
     j=back(y,j);
     return mode==0?j:mode==1?g.t[j]:g.ti[j];
    };
    assert(reverseCell(backwards)==reverse[z]);

   }
   lists++;
  }
  string next;assert(!(f>>next)&&f.eof());
  cout<<"special k="<<k<<" passed "<<lists<<" lists, "<<tot<<" seeds"<<endl;
 }
}
