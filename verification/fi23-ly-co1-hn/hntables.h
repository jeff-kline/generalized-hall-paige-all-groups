#include "freemax.h"
#include <functional>
// Permutations act on the right. 0..3 act on the left of a cell,
// 4..7 act on the right. 8 inverts and 9 conjugates.
struct Support{
 int n; L p,ip,left,right; I root,rt;vector<L>table;
 Support(L q):n(q[0].size()),p(std::move(q)),left(n),right(n),root(n,-1),rt(n,-1){
 for(auto&g:p){assert(g.size()==n);ip.push_back(inv(g));}
 for(int k:{8,9})assert(p[k]*p[k]==id(n));
 int m=0,r=0;
 for(int i=0;i<n;i++){
 if(root[i]<0){I v{i};root[i]=m++;for(int j=0;j<v.size();j++)for(int k=0;k<8;k++){
 int u=v[j],b=p[k][u];if(root[b]<0){root[b]=root[i];left[b]=left[u];left[b].push_back(k);v.push_back(b);}}}
 if(rt[i]<0){I v{i};rt[i]=r++;for(int j=0;j<v.size();j++)for(int k=4;k<8;k++){
 int u=v[j],b=p[k][u];if(rt[b]<0){rt[b]=rt[i];right[b]=right[u];right[b].push_back(k);v.push_back(b);}}}
 }
 if(m*r>2000000)cerr<<"index "<<m<<" x "<<r<<endl;
 table.resize(m);for(auto&b:table)b.resize(r);
 }
 // Change vertices to normalize x under both actions and y on the right.
 void insert(int x,int y,int z){
 for(int a=int(left[x].size())-1;a>=0;a--){int k=left[x][a];if(k<4)z=ip[k][z];else y=p[k-4][y];}
 for(int a=int(right[y].size())-1;a>=0;a--)z=ip[right[y][a]][z];
 table[root[x]][rt[y]].push_back(z);}
 void six(int x,int y,int z){
 auto&i=p[8];insert(x,y,z);insert(i[y],i[x],i[z]);insert(i[x],z,y);
 insert(z,i[y],x);insert(i[z],x,i[y]);insert(y,i[z],i[x]);}
 void add(int x,int y,int z,bool full){
 if(full){
 vector<pair<int,int>> v{{y,z}};set<pair<int,int>> seen{{y,z}};
 for(int j=0;j<v.size();j++){auto [b,c]=v[j];insert(x,b,c);for(int k=4;k<8;k++){
 auto u=make_pair(p[k][b],p[k][c]);if(seen.insert(u).second)v.push_back(u);}}
 }else{six(x,y,z);auto&o=p[9];six(o[x],o[y],o[z]);}}
 bool match(int x,int y,int z,const I&pack){
 for(int a=int(left[x].size())-1;a>=0;a--){int k=left[x][a];if(k>=4)y=p[k-4][y];}
 for(int c:table[root[x]][rt[y]]){
 for(int k:right[y])c=p[k][c];
 for(int k:left[x])if(k<4)c=p[k][c];
 if(pack[c]==z)return true;}
 return false;}
 // Represent the checked support on sectors or unions of cells.
 void check(string name,int k,L bags,bool split=false,bool packed=false){
 int N=bags.size();assert(N&&N%k==0);
 I pack(n,-1);for(int j=0;j<N;j++)for(int i:bags[j]){assert(i>=0&&i<n&&pack[i]<0);pack[i]=j;}
 I color(N,-1);L groups(k);ifstream in("hn/"+name+(split?".split":".")+to_string(k)+".cert");
 for(int j=0;j<N;j++){int x;in>>x;assert(in&&x>=0&&x<k);color[j]=x;}
 // A bag with more than one member has a single color field, unlike a selected singleton.
 for(int j=0;j<N;j++){
 groups[color[j]].push_back(j);
 for(int i:bags[j]){
 assert(pack[p[8][i]]>=0);
 int h=pack[p[9][i]];assert(h>=0&&color[h]==color[j]);
 if(split)assert(color[pack[p[8][i]]]==color[j]);}}
 for(auto&v:groups)assert(v.size()==N/k);
 for(int a=0;a<k;a++)for(int b=0;b<k;b++){
 int c=split?a*b:(a+b)%k;I cy(N),cz(N);
 for(int x:groups[a]){int y,z;in>>y>>z;assert(in);
 if(!packed){assert(y>=0&&y<n&&z>=0&&z<n);y=pack[y];z=pack[z];}
 assert(y>=0&&y<N&&z>=0&&z<N&&color[y]==b&&color[z]==c&&!cy[y]++&&!cz[z]++);
 auto test=[&](){
 for(int i:bags[x])for(int j:bags[y])if(match(i,j,z,pack))return true;
 {auto&r=p[8];
 for(int i:bags[x])for(int j:bags[z])if(match(r[i],j,y,pack))return true;
 for(int i:bags[z])for(int j:bags[y])if(match(i,r[j],x,pack))return true;}
 return false;};
 if(!test()){cerr<<name<<" failed "<<x<<" "<<y<<" "<<z<<endl;abort();}
 }}
 string junk;assert(!(in>>junk)&&in.eof());
 cout<<name<<" "<<N<<" labels in "<<k<<" parts, "<<k*k<<" lists verified"<<endl;
 }
 L single(const I&subset){L v;for(int i:subset)v.push_back(I{i});return v;}
};
