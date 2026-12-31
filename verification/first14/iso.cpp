#ifdef NDEBUG
#error enable assertions
#endif
#define VERIFY
#include "medium.cpp"
template<class X>void identify(string s,int n){
 Group<X> g(n);
 auto read=[&](int u){ifstream f("sources/"+s+"."+to_string(u));int a,b,m,d;f>>a>>b>>m>>d;assert(f&&m>0&&d==1);
 vector<unsigned short> x(m);I seen(m);for(auto&j:x){int k;f>>k;assert(f&&k>0&&k<=m&&!seen[k-1]++);j=k-1;}return x;};
 auto a=read(1),b=read(2);assert(a.size()==b.size());int m=a.size();
 auto one=a;iota(one.begin(),one.end(),0);
 auto times=[&](const auto&x,auto y){for(auto&i:y)i=x[i];return y;};
 auto order=[&](auto x){auto y=x;int j=1;while(y!=one){y=times(x,y);j++;}return j;};
 auto ab=times(a,b);int p=order(a),q=order(b),r=order(ab),t=order(times(times(ab,ab),b));
 cerr<<s<<" "<<p<<" "<<q<<" "<<r<<" "<<t<<endl;
 int x=g.first(p);I seq;
 for(int y=1;y<n;y++)if(g.cyc(y).size()==q&&g.cyc(g.mul(x,y)).size()==r){
 int w=g.mul(x,y);if(g.cyc(g.mul(g.mul(w,w),y)).size()!=t)continue;
 I ids(n,-1),Q{0};ids[0]=0;vector<decltype(a)> image{one};bool ok=true;
 for(int i=0;i<Q.size()&&ok;i++)for(int j:{x,y}){
 int z=g.mul(Q[i],j);auto f=times(image[i],j==x?a:b);
 if(ids[z]<0){ids[z]=Q.size();Q.push_back(z);image.push_back(std::move(f));}
 else if(image[ids[z]]!=f){ok=false;break;}}
 if(ok&&Q.size()==n){sort(image.begin(),image.end());assert(adjacent_find(image.begin(),image.end())==image.end());
 cout<<s<<" both generator actions commute with bijection of "<<n<<" elements. Preimages "<<x<<","<<y<<" OK"<<endl;return;}
 }
 abort();}
int main(){identify<Perm<11>>("M11",7920);identify<Mat>("J1",175560);}
