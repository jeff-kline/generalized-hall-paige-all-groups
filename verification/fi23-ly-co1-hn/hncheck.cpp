#include "hntables.h"
struct Verify:Max{
 I pocket,h1;
 Verify(){
 assert(ss.size()==3552);
 U count=0;map<int,int>counts;
 for(int i=0;i<ss.size();i++){
 assert(14400*ss[i]%bg[i]==0);
 counts[ss[i]]+=14400*ss[i]/bg[i];
 count+=302400ULL*302400/bg[i];
 assert(iv[iv[i]]==i&&ot[ot[i]]==i);}
 assert(count==273030912000000ULL);
 assert(counts[1]==42710005&&counts[2520]==120&&group.at({2520,302400}).size()==1);
 for(auto&[s,n]:counts)if(s>1)assert(n==by.at(s).size());
 for(int i:group.at({1,1}))if(pocket.size()<8&&i==iv[i]&&i==ot[i])pocket.push_back(i);else h1.push_back(i);
 for(int i=0;i<ss.size();i++)if(ss[i]==1&&bg[i]!=1&&bg[i]!=2&&bg[i]!=4)pocket.push_back(i);
 assert(pocket.size()==126&&h1.size()==2626);
 for(int i:ng){assert(G[i][p]==p&&subset(decode(names*G[i]))==31);}
 cout<<"HN partitions and orders verified"<<endl;
 }
 void seeds(string name,Support& t,function<bool(int,int,int,W,int)>check,bool full=false){
 ifstream f("hn/"+name+".seeds");int x,y,z,j=-1,hits=0;W w;assert(f);
 while(f>>x){
 f>>y>>z>>w;if(name=="res"){f>>j;assert(j>=0&&j<t.n);}assert(f);
 if(w=="_")w="";
 assert(min({x,y,z})>=0&&max({x,y,z})<t.n);
 for(int c:w){int i=c-48;assert((7<=i&&i<=10)||(name[0]!='m'&&find(ng.begin(),ng.end(),i)!=ng.end()));}
 assert(check(x,y,z,w,j));t.add(x,y,z,full);hits++;
 }
 assert(f.eof()&&hits);cout<<name<<" "<<hits<<" seed products OK"<<endl;
 }
 void layerH(int s){
 I v=s==1?h1:group.at({1,s});int n=v.size();I ix(wh.size(),-1);for(int i=0;i<n;i++)ix[v[i]]=i;
 L table(8,id(n));for(auto&b:{iv,ot}){I r;for(int i:v)r.push_back(ix[b[i]]);table.push_back(r);}
 string name="u"+to_string(s);Support t(std::move(table));
 seeds(name,t,[&](int x,int y,int z,W w,int){return rk(wh[v[x]]+w+wh[v[y]])==v[z];});
 t.check(name,s==1?1:2,t.single(id(n)));
 }
 void reservoir(){
 unordered_map<int,int>ix;vector<W> r;L step(10);
 auto push=[&](W w){int x=rank(w);assert(x<0);int k=r.size();if(ix.emplace(x,k).second)r.push_back(w);return ix.at(x);};
 for(int i:pocket){int f=r.size();assert(push(wh[i])==f);
 for(int j=f;j<r.size();j++)for(int k=0;k<8;k++){
 char c=48+ng[k%4];auto w=r[j];int b=push(k<4?c+w:w+c);step[k].push_back(b);}
 assert((r.size()-f)*bg[i]==14400);}
 int n=r.size();assert(n==330805);
 for(auto&w:r){step[8].push_back(ix.at(rank(rev(w))));step[9].push_back(ix.at(rank(out+w+rev(out))));}
 Support t(std::move(step));
 seeds("res",t,[&](int x,int y,int z,W w,int j){
 return ix.at(rank(w+r[j]))==y&&ix.at(rank(r[x]+w+r[j]))==z;});
 t.check("res",1,t.single(id(n)));
 }
 void layer(int s){
 auto&b=by.at(s);int n=b.size();I ix(rep.size(),-1);for(int i=0;i<n;i++)ix[b[i]]=i;
 L step;I inside,ext,is(n);
 for(int k=0;k<10;k++){I row;for(int i:b){auto&w=rep[i];W h(1,char(48+ng[k%4]));
 int a=k<4?rank(h+w):k<8?rank(w+h):k==8?rank(rev(w)):rank(out+w+rev(out));
 assert(a>=0&&ix[a]>=0);row.push_back(ix[a]);}
 step.push_back(std::move(row));}
 for(int i=0;i<n;i++){bool yes=act(p,G,rep[b[i]])==p;is[i]=yes;(yes?inside:ext).push_back(i);}
 string name="m"+to_string(s);Support t(std::move(step));
 seeds(name,t,[&](int x,int y,int z,W w,int){return rank(rep[b[x]]+w+rep[b[y]])==b[z];},s!=2);
 auto&d=t.p;
 if(s==2){
 assert(inside.empty());
 auto A=inv(d[0])*d[2]*d[3],B=d[4]*d[6]*d[7];auto v=orb({A,B});
 for(auto&u:v)assert(u.size()==25);
 t.check(name,2,std::move(v),false,true);
 }else if(s==10){
 assert(inside.empty());t.check(name,2,t.single(ext));
 }else if(s==3||s==12){
 t.check(name,6,t.single(ext));
 if(s==3)assert(inside.size()==25);
 else{assert(inside.size()==200);t.check("in12",2,t.single(inside),true);}
 }else{
 assert((s==60||s==360)&&inside.size()==600);
 if(s==60)t.check("in60",6,t.single(inside));
 L v2,v4;
 for(auto&v:orb({d[1],d[5]})){
 if(s==60&&is[v[0]]){for(int i:v)assert(is[i]);continue;}
 if(v.size()==4)v4.push_back(v);
 else{assert(s==360&&v.size()==2);for(int i:v)assert(d[1][i]!=i&&d[1][i]==d[5][i]);v2.push_back(v);}
 }
 t.check(name+"b4",3,std::move(v4),false,true);
 if(s==360)t.check(name+"b2",3,std::move(v2),false,true);
 }
 }
};
int main(){
 Verify v;
 for(int s:{3,10,12,60,360,2})v.layer(s);
 for(int s:{1,2,4})v.layerH(s);
 v.reservoir();
}
