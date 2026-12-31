// Separate reader. Share only element enumeration and multiplication code.
// Recreate V double cosets by direct products, not search state.
#define VERIFY
#include "medium.cpp"
#undef main
template<class G>void readcert(const G &g,int ord,I V,string fn,int k,bool aut,int expected){
 ifstream f(fn+".cert");int n,d,t=0,l=0;
 f>>n>>d;assert(f&&n>0&&n<ord&&n%k==0&&d==k);
 if(aut){int m,b;f>>t>>l>>m>>b;assert(f&&m==1&&b==V[1]&&t>0&&t<ord&&l>=ord&&l<ord*2&&g.mul(t,t)==0);}
 set<int> sub(V.begin(),V.end());assert(sub.size()==V.size()&&sub.count(0));
 for(int a:V)for(int b:V)assert(sub.count(g.mul(a,b)));
 I cells(ord,-2),reps,H;int p=V.size();
 for(int i=0;i<ord;i++)if(cells[i]==-2){
 I C;
 for(int b:V){int v=g.mul(i,b);for(int a:V)C.push_back(g.mul(a,v));}
 sort(C.begin(),C.end());C.erase(unique(C.begin(),C.end()),C.end());
 int ix=-1;if(C.size()==p){H.insert(H.end(),C.begin(),C.end());}else{assert(C.size()==p*p);ix=reps.size();reps.push_back(i);}
 for(int x:C){assert(cells[x]==-2);cells[x]=ix;}
 }
 assert(reps.size()==n&&H.size()==expected&&n*p*p+H.size()==ord);
 assert(expected<7920&&expected%(k==2?4:6)==0);
 for(int x:H)for(int y:V){bool ok=false;for(int z:V)if(g.mul(x,y)==g.mul(z,x))ok=true;assert(ok);}
 I col(n),cnt(k);for(int i=0;i<n;i++){int a;f>>a;assert(f&&0<=a&&a<k);col[i]=a;cnt[a]++;}
 for(int a:cnt)assert(a==n/k);
 int twist=0;
 if(aut&&k==6){
 for(int y:V){bool ok=false;for(int z:V)if(g.mul(l,y)==g.mul(z,l))ok=true;assert(ok);}
 assert(cells[t]<0&&cells[g.mul(l,l)]<0);
 for(int x=0;x<ord;x++){int y=g.mul(t,x);assert(cells[x]<0?cells[y]<0:(cells[y]>=0&&col[cells[x]]==col[cells[y]]));}
 twist=g.mul(l,l)?2:1;
 }
 int e=0;if(twist){e=l;while(g.mul(l,e)!=0)e=g.mul(e,l);}
 long lists=0,rows=0;
 for(int r=0;r<=twist;r++)for(int a=0;a<k;a++)for(int b=0;b<k;b++)for(int c=0;c<k;c++){
 if(k==6&&(a+b)%k!=c&&(aut||!(a/3==b/3&&a/3==c/3)))continue;
 int R=0,A,B,C;if(aut)f>>R;f>>A>>B>>C;assert(f&&r==R&&A==a&&B==b&&C==c);
 I used(n),seen(n);
 for(int x=0;x<n;x++)if(col[x]==a){
 int y,h;f>>y>>h;assert(f&&0<=y&&y<n&&0<=h&&h<p&&col[y]==b&&++used[y]==1);
 int m=reps[y];if(r)m=g.mul(g.mul(l,m),r==1?e:l);
 int z=cells[g.mul(reps[x],g.mul(V[h],m))];assert(z>=0&&col[z]==c&&++seen[z]==1);rows++;
 }
 for(int x=0;x<n;x++)assert(used[x]==(col[x]==b)&&seen[x]==(col[x]==c));lists++;
 }
 string extra;assert(!(f>>extra)&&f.eof());cout<<fn<<" H="<<H.size()<<" V="<<p<<" cells="<<n<<" lists="<<lists<<" seeds="<<rows<<" OK"<<endl;
}
template<int N>void big(string name,int ord,int a,int o,int h,int k){
 Aut<N> g(name,ord);I V=g.cyc(a);assert(V.size()==o);
 readcert(g,ord,V,name+"-"+to_string(k),k,true,h);}
int main(int argc,char**argv){string mode=argc==1?"base":argv[1];if(mode=="base"){
 Group<Mat> J(175560);
 readcert(J,175560,J.cyc(2),"J1-5-2",2,false,60);
 readcert(J,175560,J.cyc(16),"J1-19-6",6,false,114);
 Group<Perm<11>> M(7920);
 int generator=M.first(3); I x=M.cyc(generator),v;
 for(int i=1;i<7920;i++)if(i!=x[1]&&i!=x[2]&&M.mul(i,generator)==M.mul(generator,i)&&M.cyc(i).size()==3){
 for(int a:x)for(int b:M.cyc(i))v.push_back(M.mul(b,a));break;}
 assert(v.size()==9);for(int k:{2,6})readcert(M,7920,v,"M11-9-"+to_string(k),k,false,144);
 big<24>("M12d2",95040,1,3,108,2);
 big<22>("M22d2",443520,60,5,20,2);
 big<100>("J2d2",604800,1,5,600,2);
 }else if(mode=="M12")big<24>("M12d2",95040,1,3,108,6);
 else if(mode=="M22")big<22>("M22d2",443520,15,3,72,6);
 else if(mode=="J2")big<100>("J2d2",604800,1,5,600,6);
 else abort();}
