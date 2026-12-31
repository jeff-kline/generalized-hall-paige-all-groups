#define VERIFY
#include "medium.cpp"
int main(){
 Aut<100> g("J2d2",604800);
 ifstream in("J2d2-free6.cert");int n,k,t,l,s,x,y;in>>n>>k>>t>>l>>s>>x>>y;
 assert(n==960&&k==6&&s==2&&x==1&&y==24741&&l>=604800&&l<1209600);
 I v=g.closure({x,y});assert(v.size()==25);
 auto mul=[&](int a,int b){return g.mul(a,b);};
 auto conj=[&](int a,int b){return mul(mul(a,b),g.inv(a));};
 auto isv=[&](int j){return count(v.begin(),v.end(),j);};
 for(int a:v){assert(isv(conj(l,a)));for(int b:v)assert(mul(a,b)==mul(b,a));assert(a==0||g.cyc(a).size()==5);}
 I H,D,F,C(g.ord,-500);
 for(int i=0;i<g.ord;i++)if(C[i]==-500){
 set<int> cos;for(int a:v)for(int b:v)cos.insert(mul(mul(a,i),b));int tag=-1;
 if(cos.size()==25)H.insert(H.end(),cos.begin(),cos.end());
 else if(cos.size()==125){tag=-2-(int)D.size();D.push_back(i);}
 else{assert(cos.size()==625);tag=F.size();F.push_back(i);}
 for(int a:cos){assert(C[a]==-500);C[a]=tag;}}
 assert(H.size()==300&&D.size()==36&&F.size()==960&&C[l==0?0:mul(l,l)]==-1&&C[t]==-1&&t&&mul(t,t)==0);
 I col(n),cnt(k);for(int &j:col){in>>j;assert(in&&j>=0&&j<k);cnt[j]++;}
 for(int c:cnt)assert(c==160);
 for(int j=0;j<g.ord;j++)if(C[j]>=0)assert(C[mul(t,j)]>=0&&col[C[mul(t,j)]]==col[C[j]]);
 int num=0;
 for(int r=0;r<3;r++)for(int a=0;a<6;a++)for(int b=0;b<6;b++){
 int R,A,B,c;in>>R>>A>>B>>c;assert(in&&R==r&&a==A&&b==B&&c==(a+b)%6);
 I seen(n),used(n);
 for(int i=0;i<n;i++)if(col[i]==a){
 int j,h;in>>j>>h;assert(in&&j>=0&&j<n&&col[j]==b&&++used[j]==1&&h>=0&&h<25);
 int q=F[j];if(r)q=conj(l,q);if(r==2)q=mul(q,mul(l,l));
 int w=C[mul(F[i],mul(v[h],q))];assert(w>=0&&col[w]==c&&++seen[w]==1);num++;}
 }
 string junk;assert(!(in>>junk));cout<<"free OK "<<num<<" seeds"<<endl;
 set<int> P;
 for(int d:D)for(int a:v)if(a&&isv(conj(d,a))){I cyc=g.cyc(a);P.insert(*min_element(cyc.begin()+1,cyc.end()));}
 assert(P.size()==3);
 for(int a:P){int found=-1;for(int h:H)if(h&&mul(h,h)==0&&conj(h,a)==a){found=h;break;}cout<<"line "<<a<<" shift "<<found<<endl;assert(found>=0);}
 using Key=array<int,3>;
 map<Key,I> lists[2];map<Key,int> actual[2];
 for(int r=0;r<2;r++)for(int d:D){
 int w=r?mul(d,l):d;int hits=0;
 for(int a:P)for(int b:P){I cyc=g.cyc(a);for(int e=1;e<5;e++)if(conj(w,b)==cyc[e]){Key key{a,b,e};lists[r][key].push_back(d);hits++;}}
 assert(hits==1);}
 for(int r=0;r<2;r++)for(int a:P)for(int b:P){
 int num=0;for(int e=1;e<5;e++){Key K{a,b,e};if(lists[r].count(K)){assert(lists[r].at(K).size()==2);num++;}}
 assert(num==2);}
 for(int h=1;h<g.ord*2;h++)if(g.mul(h,1)==g.mul(1,h)&&g.mul(h,2)==g.mul(2,h)){
 bool central=true;for(int j=3;j<g.ord;j++)if(g.mul(h,j)!=g.mul(j,h)){central=false;break;}assert(!central);}
 cout<<"Aut centralizer trivial"<<endl;
 int tests=0;
 for(int r=0;r<2;r++){cerr<<"r="<<r<<" maps "<<lists[r].size()<<" fiber "<<lists[r].begin()->second.size()<<endl;}
 for(int r=0;r<2;r++)for(auto &ab:lists[r])for(int u=0;u<2;u++)for(auto &bc:lists[u])if(ab.first[1]==bc.first[0]){
 Key key{ab.first[0],bc.first[1],ab.first[2]*bc.first[2]%5};
 I Q=lists[r^u].at(key),A=ab.second,B=bc.second;assert(Q.size()==A.size()&&Q.size()==B.size());
 bool pass=false;
 sort(B.begin(),B.end());
 do{vector<set<int>>adj;for(int i=0;i<Q.size();i++){set<int> cs;for(int h:v){
 int q=mul(mul(A[i],h),r?conj(l,B[i]):B[i]);if(r&&u)q=mul(q,mul(l,l));cs.insert(C[q]);}
 adj.push_back(cs);}
 sort(Q.begin(),Q.end());do{bool ok=true;for(int i=0;i<Q.size();i++)if(!adj[i].count(C[Q[i]]))ok=false;if(ok)pass=true;}while(next_permutation(Q.begin(),Q.end()));
 }while(next_permutation(B.begin(),B.end()));
 assert(pass);tests++;}
 cout<<"partial OK "<<tests<<" tests"<<endl;
}
