#include "stab.h"
using T=E<100>;using L=vector<T>;
T powr(T a,int n){if(n<0)return powr(inverse(a),-n);T x=T::one();while(n--)x=x*a;return x;}
T word(T a,T b,string s){T x=T::one();for(char i:s)x=(i=='a'?a:b)*x;return x;}
T powerconj(T u,int j,T x){return powr(u,j)*x*powr(u,-j);}
struct HS:Model<100>{
 T c,d,a,b; L hv,v; 
 HS():Model<100>("HSd2"){
 c=gens[0];d=gens[1];a=powerconj(d*c,1,powr(d*d*c,10));b=powerconj(d*d*c*d*c,4,powr(d*d*c,4));
 assert(a*a==e&&powr(b,5)==e&&powr(a*b,11)==e);
 T x=powerconj(b*a,2,powr(word(a,b,"bababb"),2));T y=powerconj(b*b*a,2,powr(word(a,b,"ababb"),5));
 hv=close({x,y},10752);assert(hv.size()==10752);
 // identify normal abelian 4^3 by normal closure
 for(T&g:hv)if(powr(g,4)==e&&!(g*g==e)){
 L z{g};unordered_map<T,int,Hasher<T>> seen;seen.emplace(g,0);
 for(int i=0;i<z.size()&&z.size()<65;i++)for(T h:{x,y}){T u=h*z[i]*inverse(h);if(seen.emplace(u,0).second)z.push_back(u);}
 if(z.size()<65){v=close(z,64);if(v.size()==64)break;}}
 assert(v.size()==64);for(auto&g:v)for(auto&h:v)assert(g*h==h*g);
 }
};
