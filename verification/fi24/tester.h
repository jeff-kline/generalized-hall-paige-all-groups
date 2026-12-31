#include "f24.h"
I permN(const I&g,const I&sub,const I&idx){
 I u;for(int i:sub){int b=idx[g[i]];assert(b>=0);u.push_back(b);}return u;
}
U lower(L gen,U bound){
 // actual orbit at each step for a subgroup of the preceding stabilizer.
 int n=gen[0].size();mt19937 rnd(157);U ans=1;
 for(int l=0;l<15;l++){
 int x=0;while(x<n){bool y=false;for(auto&h:gen)y|=h[x]!=x;if(y)break;x++;}
 if(x==n)break;
 I par(n,-1),step(n);I v{x};par[x]=x;
 for(int j=0;j<v.size();j++)for(int k=0;k<gen.size();k++){int c=v[j],d=gen[k][c];if(par[d]<0){v.push_back(d);step[d]=k;par[d]=c;}}
 assert(v.size()<=bound/ans);ans*=v.size();if(ans==bound)break;
 L newg,ig;for(auto&g:gen)ig.push_back(inv(g));
 auto walk=[&](int j){I w;while(j!=x)w.push_back(step[j]),j=par[j];return w;};
 for(int a=0;a<40&&newg.size()<10;a++){
 int u=v[rnd()%v.size()],k=rnd()%gen.size(),w=gen[k][u];I f=id(n),p=walk(u);reverse(p.begin(),p.end());
 f=app(f,gen,p)*gen[k];f=app(f,ig,walk(w));assert(f[x]==x);
 if(f!=id(n))newg.push_back(f);
 }
 if(newg.empty())break;gen=std::move(newg);
 }
 return ans;
}
struct Acts:Pairs{
 I sub,idx=I(N,-1),odd,C,ori;
 U h;int m;map<int,U> rad;
 Acts(Fischer&t,int q):Pairs(t,q),m(q==t.n?2:6){
 h=4089470473293004800ULL/t.base.o[t.base.cl[q]].size()*m;
 for(auto&v:k.o)if(v.size()==(m==2?3510:3240)||(m==6&&v.size()==1))sub=sub+v;
 for(int j=0;j<sub.size();j++)idx[sub[j]]=j;
 cout<<"small domain "<<sub.size()<<" lower "<<lb(D)<<" / "<<h<<endl;
 for(int i=0;i<N;i++)if(i!=q&&i!=t.p&&t.a[i]==i&&b[i]==i){odd=t.axis(i);break;}
 assert(odd.size()==N&&ord(odd)==2&&odd[t.p]==t.p&&odd[q]==q); C=classes(false);ori=classes(true);
 for(int i=0;i<deg.size();i++)rad[C[i]]+=deg[i];
 for(auto&[i,d]:rad){assert(d%m==0);d/=m;assert(h%d==0);}
 }
 U lb(const L&v){L g;for(auto&b:v)g.push_back(permN(b,sub,idx));return lower(g,h);}
 I classes(bool oriented){
 I cp(names.size(),-1);for(int i=0;i<cp.size();i++)if(cp[i]<0){
 cp[i]=i;I v{i};
 for(int j=0;j<v.size();j++){
 int f=v[j];auto [x,y]=names[f];auto&g=reps[f];
 for(auto a:{&u,&w}){if(oriented&&a==&w)continue;
 for(int b:{rank((*a)[x],(*a)[y]),rank(g[(*a)[t.p]],g[(*a)[q]])}){
 if(cp[b]<0)cp[b]=i,v.push_back(b);assert(cp[b]==i);}
 }}}
 return cp;}
 L part(int i){
 auto[x,y]=names[i];
 assert(k.par[x]==x);
 auto hx=k.o[k.cl[x]].size()==1?K:stabil(K,k,x,7);
 Orbit o(hx,y);
 return o.o[0].size()==1?hx:stabil(hx,o,y,7);}
 I randw(int n=28){I w;while(n--)w.push_back(rng24()%D.size());return w;}
 int get(int i,int j){return C[rank(i,j)];}
 void dual(int i,int other,bool need2=false){
 auto&g=reps[i];auto a=inv(g);I start{g[t.p],g[q]};
 auto P=part(i);U p=h/rad[i];cout<<"try "<<i<<" r "<<rad[i]<<" P "<<p<<" lo "<<lb(P)<<endl;
 L gen{};int hits=0;
 for(int d=0;d<2000000;d++){
 I w=randw();auto r=app(start,D,w);
 if(get(a[r[0]],a[r[1]])!=other)continue;
 if(need2&&get(a[u[r[0]]],a[u[r[1]]])!=i)continue;
 gen.push_back(app(id(),D,w));hits++;
 L hi=P;hi.push_back(gen.back());hi.push_back(u);auto s=lb(hi);auto pow=rad[i]&-rad[i];
 if(hits<=2)cout<<" hit "<<d<<" lower "<<s<<" threshold "<<h/pow<<endl;
 if(s>h/pow){cout<<"ok "<<i<<" trial "<<d<<endl;return;}
 if(hits>=4&&i!=64){gen.push_back(u);auto s=lb(gen);cout<<"union "<<s<<endl;if(s>h/pow)return;gen.pop_back();}
 if(hits>=8)break;
 }
 cerr<<"missing "<<i<<endl;abort();}
 void evencheck(int i){
 auto Q=part(i);L gens;for(auto&z:Q)gens.push_back(permN(z,sub,idx));
 L involutions;
 for(int j=0;j<500;j++){
 auto y=id(sub.size());
 for(int k=0;k<16;k++)y=y*gens[rng24()%gens.size()];
 auto z=y;int r=1;while(z!=id(sub.size())){z=z*y;r++;assert(r<=10000);}
 if(r%2)continue;
 z=id(sub.size());for(int l=0;l<r/2;l++)z=z*y;
 for(auto&v:involutions)if(v!=z&&v*z==z*v){cout<<"Klein subgroup in stabilizer "<<i<<endl;return;}
 involutions.push_back(z);}
 abort();}
 void orders(){
 const U mult=m==2?2:1;
 assert(lb(K)==h/(m*mult));
 if(mult==2){for(int x:sub)assert(u[x]==x);for(int i=0;i<N;i++)assert(k.cl[i]==k.cl[u[i]]);}
 for(auto&c:k.o){
 int x=c[0];U order=h/m/c.size(),e=(mult==2&&u[x]==x)?2:1;
 auto&g=fixes[k.cl[x]];U d=lb(g);
 cout<<"chain "<<x<<" "<<e<<" times "<<d<<" of "<<order<<endl;
 assert(d*e==order);for(auto&l:g)assert(l[x]==x);
 if(e==2)for(int j=0;j<N;j++)assert(ix[k.cl[x]][u[j]]==ix[k.cl[x]][j]);
 }
 for(int i=0;i<names.size();i++){
 auto[x,y]=names[i];assert(C[rank(odd[x],odd[y])]==C[i]);
 assert(C[i]>=0&&rad.at(C[i])>0);
 auto &g=reps[i];if(m==6&&C[i]!=3){auto r=inv(g)*u*g;assert(r!=u&&r!=u*u);}
 }
 }
 void check2(){
 assert(rad.size()==13&&rad.at(8)==1);bool four=false;
 for(auto&g:K){int n=ord(g);if(n%4==0&&power(g,n/2)!=u)four=true;}
 assert(four);
 for(auto [i,d]:rad){
 if(i==8)continue;
 U s=h/d;assert(s%8==0);auto&g=reps[i];I r=inv(g)*u*g;bool co=r*u==u*r;
 assert(r!=u);int j=C[inverse[i]];assert(rad.at(j)==d);
 cout<<"pair "<<i<<" inv "<<j<<" r "<<d<<" s "<<s<<" commuting "<<co<<endl;
 if(d%4!=0)assert(d==1216215&&co);
 bool hit=false;for(int it=0;it<16000;it++){
 auto p=app(I{g[t.p],g[q]},D,randw());
 if(get(g[p[0]],g[p[1]])==i){hit=true;break;}}assert(hit);
 }
 }
 void split(int i,int j,bool oriented){
 auto&cp=oriented?ori:C;
 for(int r:{i,j}){
 U d=0;for(int z=0;z<names.size();z++)if(cp[z]==r){
 assert(cp[rank(odd[names[z].first],odd[names[z].second])]==r);
 d+=deg[z];}
 assert(d==rad.at(C[i])*(oriented?3:6));assert((cp[inverse[r]]==r&&oriented)||(cp[inverse[r]]==i+j-r&&!oriented));
 auto&g=reps[r];auto y=inv(g)*u*g;
 assert((y*u==u*y)==(i==24));}
 L gen=K;gen.push_back(u);if(!oriented)gen.push_back(w);
 for(auto [a,b,c]:vector<array<int,3>>{{i,i,i},{j,j,j},{i,i,j}}){
 auto&x=reps[a];auto&y=reps[b];bool ok=false;
 for(int l=0;l<200000;l++){I p{x[t.p],x[q]};for(int k=0;k<24;k++)p=p*gen[rng24()%gen.size()];
 if(cp[rank(y[p[0]],y[p[1]])]==c){ok=true;break;}}assert(ok);}
 cout<<"split "<<i<<" "<<j<<" OK"<<endl;
 }
 void inv63(){
 int i=63;auto&g=reps[i];auto a=inv(g);I start{g[t.p],g[q]};auto P=part(i);
 for(int j=0;j<60;j++){
 auto h0=app(id(),D,randw());int n=ord(h0);if(n%2)continue;auto v=power(h0,n/2);
 for(int d=0;d<3000;d++){
 I word=randw();auto r=app(app(start,D,word)*v,D,rev(word));
 if(get(a[r[0]],a[r[1]])!=i)continue;
 auto V=app(app(id(),D,word)*v,D,rev(word));assert(ord(V)==2);
 auto E=P;E.push_back(V);E.push_back(u);U b=lb(E);
 if(b>h/32){cout<<"63 involution witness "<<b<<endl;return;}break;}}
 abort();}
 void check3(){
 assert(rad.size()==15&&rad.at(3)==1&&rad.at(8)==6448150800ULL&&rad.at(64)==1166400&&rad.at(63)==393120);
 for(auto [i,r]:rad){
 assert(set<int>({0,1,3,6,7,8,14,16,23,24,33,34,41,63,64}).count(i));
 if(i==3)continue;
 auto&g=reps[i];auto y=inv(g)*u*g;bool co=y*u==u*y;
 assert(co==(i==24||i==63||i==64));
 assert(C[inverse[i]]==(i==6?41:i==41?6:i));
 assert(co||r%3==0);assert(h/r%4==0&&((r%2==0)||i==1));
 cout<<"line "<<i<<" r "<<r<<" s "<<h/r<<" commuting "<<co<<endl;}
 dual(64,8);dual(8,64,true);
 for(int i:{0,7,14,16,23,33,34})dual(i,i);
 inv63();split(1,2,true);split(24,25,true);split(6,41,false);evencheck(8);
 }
};
