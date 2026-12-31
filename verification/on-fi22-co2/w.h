#pragma once
#include "ref.h"
using Tri=array<int,3>;
struct W:Ref{
 I K{0,7,19,8},F,tag,ind,iv,revcos;vector<Key> qrep;vector<I> wcols;vector<array<int,16>> cells;
 I Wg;vector<array<int,5>> endsW;
 int roll(int k,int u,int v){return (k*24+u)*24+v;}
 W(){
 for(int i=0;i<4;i++){assert(a(K[i],K[1])==K[(i+1)%4]);assert(count(K.begin(),K.end(),mod[conj[cos[K[i]]]]));}
 for(int i=0;i<N;i++)if(count(K.begin(),K.end(),mod[i]))Wg.push_back(i);
 for(int i:cos)revcos.push_back(mod[in[i]]);
 F.assign(576*rep.size(),-1);tag=F;
 for(int k=0;k<rep.size();k++)if(mass[k]%343==0){
 for(int i=0;i<24;i++)for(int j=0;j<24;j++){
 if(F[roll(k,i,j)]>=0)continue;
 int idx=qrep.size();qrep.push_back({k,i,j});
 array<int,16> arr;int cnt=0;
 for(int u=0;u<4;u++)for(int v=0;v<4;v++){
 int x=a(K[u],i),y=a(j,K[v]);int r=roll(k,x,y);
 if(tag[r]<0){
 for(auto&f:fix[k]){
 int l=roll(k,a(x,mod[f[0]]),a(mod[in[f[1]]],y));
 assert(F[l]<0);F[l]=idx;tag[l]=cnt;
 }cnt++;}
 arr[4*u+v]=tag[r];assert(F[r]==idx);
 }
 assert(cnt==4||cnt==16);cells.push_back(arr);
 (cnt==4?iv:ind).push_back(idx);
 array<int,5>b{p,q,r,t[r],ti[r]};for(int&x:b)x=act(cos[i],S.at(rep[k],act(cos[j],x)));endsW.push_back(b);
 }}
 cerr<<"regular "<<ind.size()<<" special "<<iv.size()<<" cpu "<<clock()/1e6<<endl;
 }
 int point(int i,int j){auto [k,u,v]=qrep[i];return act(cos[u],S.at(rep[k],act(cos[v],j)));}
 int minus(int i,int j){auto [k,u,v]=qrep[i];return act(in[cos[v]],S.back(rep[k],act(in[cos[u]],j)));}
 int code(int x,int y,int v){
 int i=H.back(hp[x],y);int k=cls[z.idx[x]].at(i);
 if(mass[k]%343)return -1;
 auto&b=transport.at(z.root[x]).at(i);
 int left=mulidx[H.at(hp[x],H.at(b,r))],right=mulidx[S.back(rep[k],H.back(b,H.back(hp[x],v)))];
 assert(left>=0&&right>=0);
 return roll(k,mod[left],mod[right]);
 }
 int calc(int x,int y,int h,int mode){
 auto&v=endsW[y];
 auto eval=[&](int i){return point(x,act(h,mode?t[v[i]]:v[i]));};
 return code(eval(mode?1:0),eval(mode?0:1),eval(!mode?2:mode==1?4:3));}
};
