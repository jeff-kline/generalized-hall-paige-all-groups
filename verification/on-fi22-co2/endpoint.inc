 void paired(I&cells){
 assert(cells.size()==8100);
 int x=230670,y=234720,z=230729,u=9;
 assert(type(x)==23&&type(y)==23&&type(z)==23&&product(x,y,u)==z&&dst[x]==dst[z]);
 set<pair<int,int>> cells2;
 set<int> A,B;
 for(int j:cells){assert(type(j)==23);A.insert(dst[j]);B.insert(src[j]);cells2.emplace(dst[j],src[j]);}
 assert(A.size()==90&&B.size()==90&&cells2.size()==8100);
 map<int,int> phi;
 vector<pair<int,int>> edges{{src[y],src[z]}};
 for(int i=0;i<edges.size();i++){
 auto [a,b]=edges[i];assert(a!=b);phi[a]=b;
 for(auto&v:Rgt){
 pair<int,int> e={src[v[a]],src[v[b]]};
 if(find(edges.begin(),edges.end(),e)==edges.end())edges.push_back(e);
 }}
 assert(edges.size()==90&&phi.size()==90);for(int a:B)assert(phi.at(phi.at(a))==a);
 cout<<"paired 23 source involution 45 pairs OK"<<endl;
 }
