#include "reduced.h"
using Mask=Reduced::Mask;
bool match(const Mask&z,unsigned X,unsigned Y,unsigned Z){
 if(!X)return !Y&&!Z;
 int i=__builtin_ctz(X);
 for(unsigned s=Y;s;s&=s-1){
 int j=__builtin_ctz(s);
 for(unsigned t=z[i][j]&Z;t;t&=t-1)if(match(z,X&(X-1),Y^(s&-s),Z^(t&-t)))return true;}
 return false;}
void masks(const Mask&z,I col,int k,bool all){
 vector<unsigned> bit(k);for(int i=0;i<col.size();i++)bit[col[i]]|=1u<<i;
 for(int a=0;a<k;a++)assert(__builtin_popcount(bit[a])*k==col.size());
 for(int a=0;a<k;a++)for(int b=0;b<k;b++)for(int c=0;c<k;c++)if(all||c==(a+b)%k)assert(match(z,bit[a],bit[b],bit[c]));}
void flags(int n,int flip,const Mask&z){
 ifstream f("flags"+to_string(n)+"-"+to_string(flip)+".txt");
 set<array<int,4>> seen;for(int i=0;i<n*(n-1)*2/3;i++){
 int a[3],b[3],x[3],y[3];unsigned w[3]={};
 for(int j=0;j<3;j++){
 int &u=a[j],&v=b[j],&r=x[j],&s=y[j];f>>u>>v>>r>>s;assert(f&&u>=0&&u<v&&v<n&&r>=0&&r<2&&s>=0&&s<2);
 assert(seen.insert({u,v,r,s}).second);
 if(flip)for(int l=0;l<12;l++){
 int ubit=(0x32e>>l)&1,vbit=(0x29d>>l)&1;
 if(r==ubit&&s==vbit)w[j]|=1u<<l;}
 if(flip)assert(__builtin_popcount(w[j])==3);
 }
 assert(a[0]==a[1]&&b[0]==a[2]&&b[1]==b[2]&&(x[0]^x[1])==flip&&(y[0]^x[2])==flip&&(y[1]^y[2])==flip);
 if(flip)assert(match(z,w[0],w[2],w[1]));}
 string junk;assert(!(f>>junk)&&f.eof());assert(seen.size()==n*(n-1)*2);}
void partial(Reduced&g,Part&d){
 int n=d.ids.size();for(int r=0;r<3;r++){
 auto z=g.support(d,r);
 if(n==8){assert(g.p==243&&(d.m==1||d.m==10));
 I col=d.m==1?I{0,0,0,0,1,1,1,1}:I{0,0,1,1,0,0,1,1};masks(z,col,2,!r);}
 else if(n==6){assert(g.p==343&&d.m==3);masks(z,{0,1,2,3,4,5},6,false);if(!r)masks(z,{0,0,0,1,1,1},2,true);}
 else if(n==12){assert(g.p==343&&d.m==3);masks(z,{0,0,1,1,0,0,1,0,0,1,1,1},2,false);if(!r)for(int a:{4,6})flags(a,1,z);}
 else if(n==9){assert(g.p==343&&d.m==2);masks(z,{0,0,1,0,1,2,1,2,2},3,false);if(!r){assert(match(z,511,511,511));for(int a:{4,6})flags(a,0,z);}}
 else abort();}
 cout<<g.name<<" partial m="<<d.m<<" size="<<n<<" OK"<<endl;}
int main(int argc,char**argv){
 string s=argv[1];Reduced g(s,atoi(argv[2]));bool he=s=="Hed2";
 assert(g.parts.size()==(he?4:2)&&g.groups.at({0,1}).size()*g.p==(he?6174:s=="J3d2"?1944:58320));
 for(auto&d:g.parts)if(d.r!=g.p)partial(g,d);
 auto&d=g.parts.back();L A;I ix(g.rep[0].size(),-1);int n=d.ids.size();
 for(int i=0;i<n;i++){ix[d.ids[i]]=i;A.push_back(g.sl.unrank(g.rep[0][d.ids[i]]));}
 const T &l=d.l;T li=inv(l);
 ifstream in(s+".cert");int total=0;
 for(int k:{2,6}){
 if(!he&&k==6)continue;
 int N,K;in>>N>>K;assert(in&&N==n&&k==K);
 I cnt(k),col(n);for(int&t:col){in>>t;assert(in&&t>=0&&t<k);cnt[t]++;}
 for(int t:cnt)assert(t*k==n);
 for(int r=0;r<(he&&k==2?1:3);r++)for(int a=0;a<k;a++)for(int b=0;b<k;b++)for(int c=0;c<k;c++){
 if((r||k==6)&&(a+b)%k!=c)continue;
 int R,X,Y,Z;in>>R>>X>>Y>>Z;assert(in&&R==r&&a==X&&b==Y&&c==Z);I seen(n),used(n);
 for(int i=0;i<n;i++)if(col[i]==a){
 int j,h;in>>j>>h;assert(in&&j>=0&&j<n&&col[j]==b&&!used[j]++&&h>=0&&h<g.p);
 int x=g.sl.rank([&](int point){
 if(r)point=(r==1?li:l)[point];point=A[j][point];if(r)point=l[point];
 return A[i][g.v[h][point]];});
 int z=ix[g.cell[x]];assert(z>=0&&col[z]==c&&!seen[z]++);total++;}
 }
 }
 string other;assert(!(in>>other)&&in.eof());
 cout<<s<<" free cells="<<n<<" rows="<<total<<" OK"<<endl;
}
