#include "mathieu.h"
template<int N>void check(int k,string root){
 Octad<N> g;using T=E<N>;auto&A=g.reps;int n=A.size(),m=n/k;
 // independent orbit identifiers: canonical minimum over the whole left V
 // action on the ordered images of the fixed set, instead of the anchor.
 auto literal=[&](const T&x){U key=0;for(int a:g.O)key=key*32+x.a[a];return key;};
 auto key=[&](const T&x){
 int first=-1;for(int a:g.O)if(!(g.mask>>x.a[a]&1)){first=x.a[a];break;}
 assert(first>=0);int arg=0;for(int i=1;i<16;i++)if(g.v[i].a[first]<g.v[arg].a[first])arg=i;
 return literal(g.v[arg]*x);};
 typename Octad<N>::Dic dict(1<<(N==23?17:21));
 for(int i=0;i<n;i++){
 U z=key(A[i]);for(T &v:g.v){assert(z<=literal(v*A[i]));assert(literal(A[i]*v)==literal(A[i]));}
 dict.put(z,i);}
 string path=root+"/"+g.name;
 ifstream f(path+".colors",ios::binary);I col(n),counts(k);
 for(int &x:col){x=f.get();assert(0<=x&&x<k);counts[x]++;}
 assert(f.get()==-1&&f.eof());for(int z:counts)assert(z==m);
 long total=0;
 for(int a=0;a<k;a++)for(int b=0;b<k;b++){
 int c=(a+b)%k;ifstream in(path+"-"+to_string(k*a+b)+".bin",ios::binary);
 I seen(n),used(n);
 for(int i=0;i<n;i++)if(col[i]==a){
 int l=in.get(),h=in.get(),u=in.get();assert(in&&l>=0&&h>=0&&u>=0);
 int y=(l+256*h+65536*u)/16;assert(y>=0&&y<n&&col[y]==b&&!seen[y]++);
 int z=dict.get(key(A[i]*(g.v[l%16]*A[y])));
 assert(z>=0&&col[z]==c&&!used[z]++);total++;}
 assert(in.get()==-1&&in.eof());
 }
 cout<<g.name<<" total="<<total<<" cells="<<n<<" k="<<k<<" lists="<<k*k<<" OK"<<endl;
}
int main(){
 ifstream in("tri.rows");map<pair<int,int>,set<int>> values;
 for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)if(a/4==b/4)values[{a,b}].insert(0);
 for(int i=0;i<24;i++){
 int a,b,c,x,y,z;in>>a>>b>>c>>x>>y>>z;assert(in&&0<=a&&a<b&&b<c&&c<8&&0<=x&&x<3&&0<=z&&z<3&&(x+z)%3==y);
 values[{a,b}].insert(x);values[{a,c}].insert(y);values[{b,c}].insert(z);}
 string extra;assert(!(in>>extra)&&in.eof());assert(values.size()==28);for(auto&w:values)assert(w.second.size()==3);
 cout<<"eight points C3 template OK"<<endl;
 check<23>(3,"thirds");check<24>(3,"thirds");}
