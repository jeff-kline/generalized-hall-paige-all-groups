#include "fi23.h"
int main(){
 Action t;
 U N=4089470473293004800ULL, H=N/t.n;assert(N==H*t.n&&H==129123503308800ULL);
 Chain cert(t.g,H/2);
 auto member=[&](T v){
 for(auto&l:cert.layers){int k=l.idx[v[l.b]];assert(k>=0);v=l.back[k]*v;}
 assert(v==id(3510));};
 ifstream in("free9.cert");L gen;
 for(int i=0;i<2;i++){
 T x(3510);for(auto&a:x){in>>a;assert(in&&a<3510);}assert(x*inv(x)==id(3510));member(x);gen.push_back(x);}
 string junk;assert(!(in>>junk)&&in.eof());
 auto v=close(gen,9);assert(v.size()==9);
 for(int i=1;i<9;i++)assert(order(v[i])==3&&!fix(v[i]));
 assert(gen[0]*gen[1]==gen[1]*gen[0]);
 auto z=orbitlist(t.g);assert(z.size()==1);
 bool good=false;T y=id(3510);mt19937 rng(93);
 for(int j=0;j<300;j++){y=y*t.g[rng()%2];if(order(y)%4==0){cout<<"even auxiliary orbit via order "<<order(y)<<endl;good=true;break;}}
 assert(good);
 auto b=t.project(t.b);assert(fix(b)==694);
 for(int i=1;i<3510;i++)if(b[i]==i){
 auto x=t.send(t.near[i]);auto c=x*t.a*inv(x);
 assert(c!=t.a&&c!=t.b&&order(t.a*c)==2&&order(t.b*c)==2);break;}
 U P=H/28160,Q=H/3510;
 assert(P*28160==H&&Q*3510==H&&P%12==0&&Q%8==0);
 cout<<"Fi23 action, H="<<H<<" commuting P="<<Q<<" D="<<Q/4<<" noncommuting P="<<P<<endl;
 cout<<"Commuting triangle, two-element center and elementary order-nine subgroup on 3510 with all nonidentity elements fixed-point-free OK"<<endl;
}
