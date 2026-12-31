#pragma once
#include "on.h"
struct Ops{
 L a,b;
 void add(I x){a.push_back(x);b.push_back(inv(x));}
 int at(const I&w,int k)const{for(int t:w)k=a[t][k];return k;}
 int back(const I&w,int k)const{for(int i=w.size();i--;)k=b[w[i]][k];return k;}
 I full(const I&w)const{I x=id();for(int t:w)x=a[t]*x;return x;}
 I rev(I w)const{reverse(w.begin(),w.end());for(int&x:w)x^=1;return w;}
 void both(I x){add(x);add(inv(x));}
};
I cat(I a,const I&b){a.insert(a.end(),b.begin(),b.end());return a;}
struct Pairs{
 L g=readg(),s=words(g,1),w=words(g,7);Orbits o{ s }; L h=kernel(w,o);Orbits z{h};
 int p=-1,q=-1,r=-1;Ops S,H;L sp=L(n),hq=L(n),hp=L(n);I root=I(n,-1),fr=I(n,-1);I sr;
 L rep,sch;I mass;vector<map<int,int>> cls;map<int,map<int,I>> transport;
 Pairs(){
 assert(o.sets.size()==2&&o.sets[0].size()==122760);
 for(auto&a:g)for(int i=0;i<n;i++)assert(o.idx[a[i]]==(o.idx[i]^o.idx[a[0]]));
 for(auto&a:h)for(int i=0;i<n;i++)assert(o.idx[a[i]]==o.idx[i]);
 for(auto&a:z.sets){if(a.size()==1)(o.idx[a[0]]?q:p)=a[0];if(a.size()==8232&&r<0)r=a[0];}
 assert(p>=0&&q>=0&&r>=0);cerr<<"p q r "<<p<<" "<<q<<" "<<r<<endl;
 for(auto&x:s)S.both(x);
 for(auto&x:h)H.both(x);
 I l{p};root[p]=p;
 for(int i=0;i<l.size();i++)for(int j=0;j<S.a.size();j++){int x=l[i],y=S.a[j][x];if(root[y]<0){l.push_back(y);root[y]=p;sp[y]=cat(sp[x],I{j});}}
 assert(l.size()==122760);
 I orbit{q};fr[q]=q;
 for(int x:l){for(int j=0;j<S.a.size();j++){
 int y=S.a[j][x];auto u=cat(cat(sp[x],I{j}),S.rev(sp[y]));
 if(fr[S.at(u,q)]>=0)continue;
 I a=S.full(u);assert(a[p]==p);sch.push_back(u);S.both(a);assert(S.a.size()<80);
 for(int k=0;k<orbit.size();k++)for(int t=4;t<S.a.size();t++){int v=S.a[t][orbit[k]];if(fr[v]<0){fr[v]=q;hq[v]=cat(hq[orbit[k]],I{t});orbit.push_back(v);}}
 cerr<<"stabilizer orbit "<<orbit.size()<<endl;assert(orbit.size()<=456);
 if(orbit.size()==456)break;}
 if(orbit.size()==456)break;}
 assert(orbit.size()==456&&order==122760ULL*456*8232);
 for(auto&o1:z.sets){for(int v:o1)if(v!=o1[0]){int j=z.via[v];hp[v]=cat(hp[H.b[2*j][v]],I{2*j});}}
 cls.resize(z.sets.size());
 for(auto&a:z.sets)if(o.idx[a[0]]==0){
  int x=a[0];L U{{}},gg;set<int> have{r};
  for(int v:a){
   if(U.size()*a.size()==8232)break;
   for(int j=0;j<h.size();j++){
    int y=h[j][v];auto u=cat(cat(hp[v],I{2*j}),H.rev(hp[y]));
    if(have.count(H.at(u,r)))continue;
    gg.push_back(u);
    for(int k=0;k<U.size();k++)for(auto&b:gg){
     if(have.insert(H.at(b,H.at(U[k],r))).second)U.push_back(cat(U[k],b));
    }
   }
  }
  assert(U.size()*a.size()==8232);
  auto&c=cls[z.idx[x]];
  for(int i:orbit){
   int y=S.at(sp[x],i);if(c.count(y))continue;
   int nb=rep.size();
   rep.push_back(cat(hq[i],sp[x]));int m=c.size();
   for(auto&t:U){int j=H.at(t,y);if(c.emplace(j,nb).second)transport[x][j]=t;}
   mass.push_back((c.size()-m)*a.size());
  }
  assert(c.size()==456);
 }
 map<int,int> counts;for(int m:mass){assert(8232%m==0);counts[8232/m]++;}
 cerr<<"H cells "<<rep.size()<<" stabilizer:count ";for(auto [b,c]:counts)cerr<<b<<":"<<c<<" ";cerr<<endl;
 }
};
