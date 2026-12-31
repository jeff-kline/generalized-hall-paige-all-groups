#ifdef NDEBUG
#error require assertions
#endif
#include "suw.h"
int main(int argc,char**argv){
 SU g;int type=atoi(argv[1]);auto&B=g.types.at(type);assert(B.size()==(type==1?40500:19620));
 L A;I ix(g.ords.size(),-1);int n=B.size(),m=n/3;
 for(int i=0;i<n;i++){ix[B[i]]=i;A.push_back(g.sl.unrank(g.ords[B[i]]));}
 auto eval=[&](int r,int x,int y,int h){
 Six p=g.O;auto&u=g.w[h];auto&v=A[x];auto&w=A[y];for(auto&z:p){if(r)z=(r==1?g.ti:g.t)[z];z=w[z];if(r)z=g.t[z];z=v[u[z]];}
 auto it=g.keys.find(g.canon(p));return it==g.keys.end()?-1:ix[it->second];};
 ifstream in;string file="suz"+to_string(type)+".cert";mt19937 rng(758);
 I col(n),P(n);vector<I> groups(3);
 {in.open(file);for(int&i:col){in>>i;assert(in&&i>=0&&i<3);}}
 for(int i=0;i<n;i++)groups[col[i]].push_back(i);
 for(auto&a:groups)assert(a.size()==m);
 for(int r=0;r<3;r++)for(int a=0;a<3;a++)for(int b=0;b<3;b++){
 int c=(a+b)%3;I sol(n,-1),h(n),pos(n,-1),X=groups[a],Y=groups[b];
 for(int i:groups[a]){in>>sol[i]>>h[i];assert(in);}
 I seen(n),used(n);
 for(int i:groups[a]){int y=sol[i];assert(y>=0&&y<n&&col[y]==b&&!seen[y]++&&h[i]>=0&&h[i]<3072);
 int z=eval(r,i,y,h[i]);assert(z>=0&&col[z]==c&&!used[z]++);}
 }
 {string extra;assert(!(in>>extra)&&in.eof());}cout<<"Suz W stabilizer="<<type<<" OK seeds="<<27*m<<endl;
}
