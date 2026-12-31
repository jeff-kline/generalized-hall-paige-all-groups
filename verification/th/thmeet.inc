 vector<L> back;
 int meet(const M&y,const M&z,bool all=true,int save=10){
 if(back.empty())for(auto&vv:lifts){back.emplace_back();for(auto&u:vv)back.back().push_back(inv(u));}
 int k=p==2?2:1,na=1,nb=p;
 for(int j=0;j<ord.size();j++)(j<k?na:nb)*=ord[j];
 auto partial=[&](int i,int a,int b,bool rev,const M&w){M t=w;
 if(rev){for(int j=a;j<b;j++){int r=i%ord[j];i/=ord[j];if(r)t=lifts[j][r]*t*back[j][r];}}
 else{int e=i%p;i/=p;while(e--)t=(p==2?x:x*x)*t*x;for(int j=b-1;j>=a;j--){int r=i%ord[j];i/=ord[j];if(r)t=back[j][r]*t*lifts[j][r];}}
 if(p==3)t=axis(t);return t;};
 unordered_map<M,I,hashM> A;for(int j=0;j<nb;j++)A[partial(j,k,ord.size(),false,y)].push_back(j);
 count=0;first.clear();full=true;stabilizers.clear();
 for(int j=0;j<na;j++){
 auto t=partial(j,0,k,true,z);auto it=A.find(t);if(it==A.end())continue;
 for(int i:it->second){count++;
 if(first.empty()||stabilizers.size()<save){int a=j,b=i/p;I code(ord.size());
 for(int l=0;l<k;l++)code[l]=a%ord[l],a/=ord[l];
 for(int l=ord.size()-1;l>=k;l--)code[l]=b%ord[l],b/=ord[l];
 code.push_back(i%p);if(first.empty())first=code;auto u=lift(code);
 assert(y*u==u*z||(p==3&&y*u==u*(z*z)));stabilizers.push_back(u);}
 if(!all)return count;}}
 return count;}
 int between(const M&y,const W&v,const M&z,const W&w,bool all=false,int save=10){
 if(!all&&y==z){first=I(ord.size()+1);stabilizers={one};return 1;}
 maps(y,v,z,w,all,save);if(!full)return meet(y,z,all,save);return count;}
