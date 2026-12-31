#ifdef NDEBUG
#error enable assertions
#endif
#define VERIFY
#include "medium.cpp"
template<int N>void testauto(string name,int ord,int p,int hsize,bool split){
 Aut<N> g(name,ord);ifstream f(split?"M12-split.cert":"M22d2-free6.cert");int n,k,t,l=0,s;f>>n>>k>>t;if(!split)f>>l; f>>s;assert(f&&k==6&&n>0&&n%k==0&&n*p*p+hsize==ord&&s>0&&s<=4);
 I gen(s);for(int &x:gen){f>>x;assert(f&&x>0&&x<ord);}I v=g.closure(gen);assert(v.size()==p&&count(v.begin(),v.end(),t)&&t&&g.mul(t,t)==0);
 if(!split)assert(l>=ord&&l<2*ord&&g.mul(l,l)==0);
 int nc=split?2:1;
 vector<I>rep(nc),col(nc,I(n));I cell(ord*nc,-2);
 for(int r=0;r<nc;r++){
 for(int i=ord*r;i<ord*(r+1);i++)if(cell[i]==-2){
 I z{i};set<int> used{i};for(int q=0;q<z.size();q++)for(int a:gen)for(int w:{g.mul(z[q],a),g.mul(a,z[q])})if(used.insert(w).second)z.push_back(w);
 bool inside=split?g.mul(i,t)==g.mul(t,i):z.size()==p;
 if(!inside)assert(z.size()==p*p);
 for(int x:z){assert(cell[x]==-2&&x/ord==r);if(split)assert((g.mul(x,t)==g.mul(t,x))==inside);cell[x]=inside?-1:int(rep[r].size());}
 if(!inside)rep[r].push_back(i);
 }
 assert(rep[r].size()==n);
 I cnt(k);for(int&c:col[r]){f>>c;assert(f&&c>=0&&c<k);cnt[c]++;}for(int c:cnt)assert(c==n/k);
 }
 if(!split)for(int x:v){int y=g.mul(l,g.mul(x,l));assert(count(v.begin(),v.end(),y));}
 int rows=0;
 for(int r=0;r<(split?4:2);r++)for(int a=0;a<k;a++)for(int b=0;b<k;b++){
 int u=split?r/2:0,w=split?r%2:0,c=(a+b)%6;
 int R,A,B,C;f>>R>>A>>B>>C;assert(f&&R==r&&A==a&&B==b&&C==c);
 I used(n),seen(n);
 for(int i=0;i<n;i++)if(col[u][i]==a){
 int j,d;f>>j>>d;assert(f&&j>=0&&j<n&&d>=0&&d<p&&col[w][j]==b&&++used[j]==1);
 int y=rep[w][j];if(!split&&r)y=g.mul(l,g.mul(y,l));
 int z=g.mul(g.mul(rep[u][i],v[d]),y);assert(z/ord==(u^w));int q=cell[z];
 assert(q>=0&&col[u^w][q]==c&&++seen[q]==1);rows++;}
 }
 string extra;assert(!(f>>extra)&&f.eof());
 cout<<name<<" V="<<p<<" t="<<t<<" H="<<hsize<<" cells="<<n<<" seeds="<<rows<<" OK"<<endl;
}
int main(){testauto<24>("M12d2",95040,8,192,true);testauto<22>("M22d2",443520,16,5760,false);}
