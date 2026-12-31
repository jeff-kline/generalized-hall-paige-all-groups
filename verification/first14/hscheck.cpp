#ifdef NDEBUG
#error tests require assertions
#endif
#include "hscells.h"
using Key=array<int,3>;
int main(int argc,char**argv){HScells g;assert(g.v.size()==64&&g.hv.size()==10752);
 set<int> squares;unordered_map<T,int,Hasher<T>>iv;
 for(int i=0;i<64;i++)iv.emplace(g.v[i],i);
 for(auto&u:g.v){squares.insert(iv.at(u*u));assert(powr(u,4)==g.e);}assert(squares.size()==8);
 for(int r=0;r<2;r++)for(auto n: {1,16,64})assert((g.by.at({r,n}).size()==(n==1?168:n==16?294:10752)));
 for(auto&x:g.hv)for(auto&y:g.v)assert(iv.count(x*y*inverse(x)));
 map<Key,I> maps[2];set<int> objs;
 for(int r=0;r<2;r++)for(int j:g.by.at({r,16})){
 auto&x=g.R[j];I a,b;
 for(int i=1;i<64;i++){auto y=iv.find(x*g.v[i]*inverse(x));if(y!=iv.end()&&!squares.count(i)){a.push_back(y->second);b.push_back(i);}}
 assert(a.size()==2&&g.v[a[0]]*g.v[a[1]]==g.e&&g.v[b[0]]*g.v[b[1]]==g.e);
 int u=min(a[0],a[1]),w=b[0];objs.insert(u);objs.insert(w);
 maps[r][{u,w,int(u!=a[0])}].push_back(j);}
 assert(objs.size()==7);
 for(int r=0;r<2;r++)for(int a:objs)for(int b:objs)for(int t=0;t<2;t++)assert((maps[r].at({a,b,t}).size()==3));
 long pairs=0,hits=0;
 for(int r:{0,1})for(int u:{0,1})for(auto&[p,A]:maps[r])for(auto&[q,B]:maps[u])if(p[1]==q[0]){
 auto &C=maps[r^u].at({p[0],q[1],p[2]^q[2]});
 for(int a:A)for(int b:B){int bits=0;for(auto &v:g.v){int c=g.cell(g.R[a]*v*g.R[b]);for(int j=0;j<3;j++)if(c==C[j])bits|=1<<j;if(bits==7)break;}
 if(bits!=7){cerr<<"FAIL "<<a<<" "<<b<<" "<<bits<<endl;return 1;}
 pairs++;hits+=3;}
 }
 cout<<"HS partial OK objects="<<objs.size()<<" pairs="<<pairs<<" triples="<<hits<<endl;

 ifstream in("hs.cert");int n,k;in>>n>>k;assert(in&&n==10752&&k==3);int m=n/k;
 vector<I> col(2,I(n));vector<I> rep{g.by.at({0,64}),g.by.at({1,64})};I idx(g.R.size(),-1);
 for(int r:{0,1}){I cnt(k);for(int i=0;i<n;i++){idx[rep[r][i]]=i;int &t=col[r][i];in>>t;assert(in&&t>=0&&t<k);cnt[t]++;}for(int c:cnt)assert(c==m);}
 int ct=0;
 for(int r=0;r<4;r++)for(int a=0;a<3;a++)for(int b=0;b<3;b++){
 int c=(a+b)%3,u=r/2,w=r%2,R,A,B,C;in>>R>>A>>B>>C;assert(in&&R==r&&A==a&&B==b&&C==c);
 I seen(n),used(n);
 for(int i=0;i<n;i++)if(col[u][i]==a){
 int y,h;in>>y>>h;assert(in&&y>=0&&y<n&&col[w][y]==b&&!used[y]++&&h>=0&&h<64);
 int z=g.cell(g.R[rep[u][i]]*(g.v[h]*g.R[rep[w][y]]));int j=idx[z];assert(j>=0&&rep[u^w][j]==z&&col[u^w][j]==c&&!seen[j]++);ct++;}
 }
 string extra;assert(!(in>>extra)&&in.eof());cout<<"HS free OK lists=36 seeds="<<ct<<endl;
}
