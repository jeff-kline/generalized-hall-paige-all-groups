#include "geo.h"
int order(const T&x){int k=1;I a(x.size());for(int i=0;i<x.size();i++)if(!a[i]){
 int j=i,n=0;do{a[j]=1;j=x[j];n++;}while(j!=i);k=lcm(k,n);}return k;}
int fix(const T&x){int n=0;for(int i=0;i<x.size();i++)n+=x[i]==i;return n;}
