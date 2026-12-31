#include "thchain.h"
using W=vector<U>;
U mix(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Data:Base,BSG{
 U h,idx;vector<I> test;W rel;L pv2;
 Data(int p):Base(p),BSG((Base&)*this),h(bound*p),idx(90745943887872000ULL/h){
 move3();if(p==3)for(auto&y:probe->v)pv2.push_back(y*y);auto t=id(n);
 for(int k=layers.size()-1;k>=0;k--){

 if(k==0){for(int j=0;j<n;j++)rel.push_back(mix(t[j]+23));}

 // t is not necessarily a partition. Recompute minimum over point-stabilizer orbits
 t=id(n);for(int l=k;l<layers.size();l++){auto q=t;for(auto&v:layers[l].acts)for(int j=0;j<n;j++)t[j]=min(t[j],q[v[j]]);}
 // Fixes for next comparison computed separately below.
 }
 I known(n);for(int k=0;k<layers.size();k++){I u;for(int j=0;j<n;j++)if(!known[j]){
 bool ok=true;for(int l=k+1;l<layers.size()&&ok;l++)for(auto&v:layers[l].acts)if(v[j]!=j){ok=false;break;}
 if(ok)known[j]=1,u.push_back(j);}test.push_back(u);cout<<"test "<<k<<" "<<u.size()<<endl;}
 }
 W refine(const W&color){W ret(n);for(int j=0;j<n;j++){auto&v=layers[0].acts[layers[0].which[j]];U z=0;
 for(int i=0;i<n;i++)z+=rel[i]*color[v[i]];ret[j]=mix(z+1642517*color[j]);}return ret;}
 W colors(const M&y,int l=1){
 W v(n);auto z=tr(p==3?y^(y*y):y);
 for(int i=0;i<n;i++)v[i]=prod(z,probe->v[i])+(p==3?prod(z,pv2[i]):0);
 if(p==2&&l>=2){auto k=x*y;auto w=k;for(int j=0;j<6;j++){w=w*k;auto t=tr(w);
 for(int i=0;i<n;i++)v[i]=2*v[i]+prod(t,probe->v[i]);}}
 if(l>=3){for(int i=0;i<n;i++){auto t=probe->v[i];auto w=y*t;
 v[i]=v[i]*256+order(w)+(p==3?order(y*t*t):0);}}
 return refine(v);}
 U visited=0,cap=1000000;I first;int count=0;bool full=true;L stabilizers;
 int maps(const M&y,const W&v,const M&z,const W&w,bool all=true,int save=10){
 I code(layers.size());visited=count=0;first.clear();full=true;stabilizers.clear();
 auto zz=p==3?z*z:z;
 function<void(int,const I&)> search=[&](int k,const I&pre){
 for(int j=0;j<layers[k].acts.size();j++){auto&f=layers[k].acts[j];bool ok=true;
 if(++visited>cap){full=false;return;}
 for(int i:test[k])if(v[i]!=w[pre[f[i]]]){ok=false;break;}
 if(!ok)continue;code[k]=j;
 if(k+1<layers.size()){search(k+1,f*pre);if(!full||(!all&&count))return;continue;}
  auto act=[&](V u,const M&m){V t{};for(int j=0;j<4;j++){U x=u[j];while(x){t=t^m[j*64+__builtin_ctzll(x)];x&=x-1;}}return t;};
 auto image=[&](V u){for(int i=code.size()-1;i>=0;i--)if(code[i])u=act(u,lifts[i][code[i]]);return u;};
 V u=one[0],w0=y[0];bool good=false;
 for(int e=0;e<p;e++){auto t=image(u),tt=image(w0);if(act(t,z)==tt||(p==3&&act(t,zz)==tt)){good=true;break;}u=act(u,x);w0=act(w0,x);}
 if(!good)continue;
 auto g=matrix(code);

 for(int e=0;e<p;e++){
 auto a=y*g;if(a==g*z||(p==3&&a==g*zz)){count++;if(first.empty()){first=code;first.push_back(e);}
 if(stabilizers.size()<save)stabilizers.push_back(g);if(!all)return;}
 if(e+1<p)g=x*g;}
 }};
 search(0,id(n));return count;}
 M lift(I v){int e=v.back();v.pop_back();return pw(x,e)*matrix(v);}
};
