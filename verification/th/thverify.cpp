#include "thorbs.h"
int two(int n){assert(n>0);return __builtin_ctz(n);}
struct Verify:Data{
 #include "thmeet.inc"
 struct Row{M y,g,gi;int s;L stab;bool com;};
 vector<Row> r;L ops;map<U,int> seen;I paired,done;
 M evalw(string w){M u=one;for(char j:w)u=u*ops.at(j-'0');return u;}
 U key(const M&y,const W&v){U u=0;for(U j:v)u+=mix(j);
 int i=order(x*y),j=p==3?order(x*y*y):i;if(p==2){if(i==2)u+=probe->idx.count(y);if(i<=12)u+=mix(rk(x*y^one));}return u+mix(100*min(i,j)+max(i,j));}
 W sig(const M&y){return colors(y,p==2?2:1);}
 int orb(M y){y=take(y,p);assert(y!=x);return seen.at(key(y,sig(y)));}
 I per(const M&g){I v;auto gi=inv(g);for(auto&q:probe->v)v.push_back(probe->idx.at(take(gi*q*g,p)));return v;}
 // Orbit factors for a subgroup of H/A preserving one component.
 int power2(P G){
 int c=0;for(int k=0;k<3;k++){
 int pt=layers[k].b;I pos(n,-1),o{pt};P trn{id(n)};pos[pt]=0;
 for(int i=0;i<o.size();i++)for(auto&f:G)if(pos[f[o[i]]]<0){
 pos[f[o[i]]]=o.size();o.push_back(f[o[i]]);trn.push_back(trn[i]*f);}
 c+=two(o.size());
 P next;for(int i=0;i<32;i++){int a=rng()%o.size();auto&f=G[rng()%G.size()];
 next.push_back(trn[a]*f*inverse(trn[pos[f[o[a]]]]));}
 G=next;}return c;}
 bool component(int i,const M&g){
 auto&u=r[i];if(two(order(g))>two(u.s))return true;
 P G{per(g)};
 if(i==0){for(int l=1;l<layers.size();l++)for(int j=0;j<6;j++)G.push_back(layers[l].acts[rng()%ord[l]]);}
 else for(int k=0;k<min(10,(int)u.stab.size());k++)G.push_back(per(u.stab[u.stab.size()>10?rng()%u.stab.size():k]));
  if(i==210){
 ifstream f("th/extra");int j;string word;
 while(f>>j>>word)if(j==i){auto h=evalw(word);assert(take(conj(x,h),p)==x);auto v=conj(u.y,h);assert(!same(i,v)&&rel(i,v)==i);G.push_back(per(h));}}
 int t=power2(G);if(t<=two(u.s))cout<<"DEF "<<i<<" "<<t<<" "<<two(u.s)<<endl;
 return t>two(u.s);
}
 int rel(int i,const M&v){return orb(r[i].g*v*r[i].gi);}
 bool same(int i,M v){for(int j=0;j<p;j++){if(take(v,p)==r[i].y)return true;v=(p==2?x:x*x)*v*x;}return false;}
 Verify(int prime):Data(prime){
 assert(order(a)==2&&order(b)==3&&order(a*b)==19);assert(order(x)==p&&take(conj(x,transit),p)==Base::r);
 for(auto&y:g)assert(take(conj(x,y),p)==x);
 for(auto&v:probe->v)assert(commute(x,v));
 assert(static_cast<unsigned char>(1)==*reinterpret_cast<const unsigned char*>(&one[0][0]));
 assert(layers[0].b==0);
 for(int l=0;l<layers.size();l++){
   assert(lifts[l][0]==one);
   for(int j=0;j<ord[l];j++){
     auto &t=lifts[l][j];
     assert(take(conj(x,t),p)==x);
     for(int z=0;z<l;z++)assert(layers[l].acts[j][layers[z].b]==layers[z].b);
     assert(layers[l].which[layers[l].acts[j][layers[l].b]]==j);
   }
 }

 if(p==2){bool ok=false;for(int j=0;j<200;j++){auto u=walk(g);int l=order(u);if(l%4==0&&(l%8==0||pw(u,l/2)!=x))ok=true;}assert(ok);}else assert(!commute(g[0],x)||!commute(g[1],x));
 ops={a,b,b*b,g[0],g[1],transit};for(int j=0;j<6;j++)ops.push_back(inv(ops[j]));ops.push_back(x);ops.push_back(inv(x));
 for(int i=1;i<layers.size();i++)for(auto&f:layers[i].acts)for(int j=0;j<n;j++)assert(relations()[f[j]]==relations()[j]);
 cap=260000;
 ifstream f("th/"+to_string(p)+"rows");string path;int i,s;U total=1;
 while(f>>i>>path>>s){assert(i==r.size());auto w=evalw(path),wi=inv(w);auto y=take(wi*x*w,p);
 assert(y!=x);auto v=sig(y);assert(seen.emplace(key(y,v),i).second);
 stabilizers.clear();
 if(i==0){assert(y==Base::r&&y==probe->v[0]&&h==s*n);}
 else assert(between(y,v,y,v,true,p==3?3000:0)==s);
 assert(h%s==0);total+=h/s;r.push_back({y,w,wi,s,stabilizers,commute(x,y)});
 cout<<"orb "<<i<<" s "<<s<<" rem "<<idx-total<<endl;
 }
 assert(f.eof());assert(total==idx&&r.size()==(p==2?37:236));done=I(r.size());
 for(auto&u:r)paired.push_back(orb(u.g*x*u.gi));
 int np=0;
 for(int i=0;i<r.size();i++){
 auto&z=r[i];int j=paired[i];assert(paired[j]==i&&z.s==r[j].s&&z.com==r[j].com);
 int q=z.com?p:1;assert(z.s%(q*q)==0);int b=z.s/(q*q);U m=h/z.s*q;assert(m%p==0);m/=p;
 if(i!=231)assert(m%2==0);
 assert(b>=1);
 if(z.com){if(p==3)assert(i==0||i==210||i==206);assert(i==j);cout<<"COMM "<<i<<" m="<<m<<" b="<<b<<endl;}
 np+=i<j;}
 cout<<"pairs "<<np<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 const W& relations(){return Data::rel;}
 void hits(){
 ifstream f("th/"+to_string(p)+"hits");int i,j,l;string w;
 while(f>>i>>j>>l>>w){
 assert(i>=0&&i<r.size()&&j==(p==3?paired[i]:i));
 int e=1;auto k=w.find('.');if(k!=string::npos)e=stoi(w.substr(0,k)),w=w.substr(k+1);
 auto u=pw(evalw(w),e);assert(take(conj(x,u),p)==x);auto z=conj(r[j].y,u);
 assert(rel(i,z)==l&&(l==i||l==paired[i]));
 if(p==3&&i==j){
 assert(!same(i,z));
 if(i==222||i==225){assert(!r[i].com&&(h/r[i].s)%12==0);done[i]=1;cout<<"DICHOTOMY "<<i<<endl;}else {assert(component(i,u));done[i]=1;}
 }else done[i]=done[j]=1;}
 }
 void special(){
 // 232
 int i=232;assert(paired[i]==i&&!r[i].com);auto u=evalw("4434343444343344343433433334434334333444343434");
 auto z=conj(r[i].y,u);assert(!same(i,z)&&rel(i,z)==i);
 if(component(i,u))done[i]=1;
 // 231
 i=231;assert(paired[i]==i&&!r[i].com);auto y=r[i].y;if(order(x*y)!=3)y=y*y;
 assert(order(x*y)==3&&order(x*y*y)==2&&h/r[i].s==9477);
 auto q=conj(y,x);assert(order(y*q)==3&&order(y*q*q)==2);
 assert(r[i].s==2688&&r[i].stab.size()==2688);
 L iv;for(auto&k:r[i].stab)if(k!=one&&k*k==one&&k*x==x*k)iv.push_back(k);
 bool klein=false;for(auto&k:iv)if(k!=iv[0]&&commute(k,iv[0])){klein=true;break;}
 assert(klein);done[i]=1;

 // Exchange 206 and 172
 i=206;int j=172;
 assert(paired[i]==i&&r[i].com&&r[i].s==1944);
 assert(paired[j]==j&&!r[j].com&&r[j].s==3);
 u=evalw("44433443434333334334434333333434");
 assert(rel(i,conj(r[i].y,u))==j);
 if(component(i,u))done[i]=1;
 auto d=matrix({25,62,2}),w=lift({214,412,8,0});
 assert(take(conj(x,d),3)==x);assert(d*x==x*d&&w*x!=x*w&&take(conj(x,w),3)==x);
 auto B=r[j].y;auto t=conj(B,d);assert(!same(j,t)&&same(j,conj(B,d*d*d)));
 assert(r[j].stab.size()==3);
 for(auto&k:r[j].stab)assert(same(j,conj(B,d*k*inv(d))));
 assert(rel(j,conj(B,w))==i&&rel(j,conj(t,w))==j);
 cout<<"exchange ok"<<endl;
 }
 void run(){hits();if(p==3)special();for(int i=0;i<done.size();i++)if(!done[i])cout<<"GAP "<<p<<" "<<i<<endl;
 assert(all_of(done.begin(),done.end(),[](int i){return i>0;}));cout<<"END "<<p<<" "<<count_if(done.begin(),done.end(),[](int i){return i>0;})<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;}
};
int main(int argc,char**argv){for(int p:{3,2})if(argc==1||p==atoi(argv[1])){Verify t(p);t.run();}}
