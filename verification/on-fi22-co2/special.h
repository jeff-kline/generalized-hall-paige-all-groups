#pragma once
#include "w.h"
struct Special:W{
 int l=-1;I cent,flag,psi,lookup;L target;I lefts,rights,xid;
 int powr(int i,int k){int x=0;while(k--)x=m(x,i);return x;}
 Special(){
 for(int i:Wg)if(mod[i]==7&&powr(i,4)==0){l=i;break;}
 assert(l>=0);
 I tr(N,-1);
 for(int v:V){int d=m(m(v,l),in[v]);tr[d]=v;tr[in[d]]=v;if(d==l)cent.push_back(v);}
 assert(cent.size()==7);
 int L=conj[l];assert(tr[L]>=0);int fixT=in[tr[L]];
 I adj=H.full(wds[fixT]);t=adj*t;ti=inv(t);
 assert((t*H.full(wds[l])*ti==H.full(wds[l]))||(t*H.full(wds[l])*ti==H.full(wds[in[l]])));
 lookup.assign(4*qrep.size(),-1);
 for(int id:iv){
 int k=qrep[id][0],i=qrep[id][1],j=qrep[id][2];int a=-1,b=-1;
 for(auto&v:fix[k]){
 int x=m(m(cos[i],v[0]),in[cos[i]]),y=m(m(in[cos[j]],v[1]),cos[j]);
 if(mod[x]==7){assert(a<0&&tr[x]>=0&&tr[y]>=0);a=in[tr[x]];b=tr[y];}}
 assert(a>=0);
 for(int u=0;u<4;u++){
 int x=m(a,cos[i]),y=m(cos[j],m(b,powr(l,u)));
 auto go=[&](int e){return act(x,S.at(rep[k],act(y,e)));};
 I row{go(p),go(q),go(r),go(ti[r]),go(t[r])};
 int z0=code(row[0],row[1],row[2]);assert(z0>=0&&F[z0]==id&&tag[z0]==u);
 assert(lookup[4*id+u]<0);lookup[4*id+u]=target.size();
 int bit=go(act(l,r))!=act(l,row[2]);assert(!bit||go(act(l,r))==act(in[l],row[2]));
 flag.push_back(bit);
 lefts.push_back(x);rights.push_back(y);xid.push_back(k);target.push_back(row);
 }}
 assert(target.size()==3288);
 cerr<<"levels "<<count(flag.begin(),flag.end(),0)<<" "<<count(flag.begin(),flag.end(),1)<<" cpu "<<clock()/1e6<<endl;
 }
 int eval(int i,int j,int h,int mode){
 auto&b=target[j];
 auto f=[&](int pt){int a=b[pt];if(mode)a=t[a];return act(lefts[i],S.at(rep[xid[i]],act(m(rights[i],cent[h]),a)));};
 int z=code(f(mode?1:0),f(mode?0:1),f(mode==0?2:mode==1?3:4));
 if(z<0)return -1;
 return lookup[4*F[z]+tag[z]];
 }
};
