#include "compact.h"
L findco(){
 L v=pcore("Co3",5,3,243),h=evalword("Co3",5);
 T e=id(276);for(auto&x:v)assert(power(x,3)==e);
 T x=e;mt19937 rng(237);
 for(int i=0;i<10000;i++){
 x=x*h[rng()%2];if(x!=e&&power(x,11)==e){
 L out;T t=e;for(int j=0;j<11;j++){for(auto&g:v)out.push_back(t*g);t=t*x;}
 for(auto&g:v){T z=x*g*inv(x);assert(count(v.begin(),v.end(),z));}
 return out;}}
 abort();
}
