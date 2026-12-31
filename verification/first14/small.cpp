// Small group models and free double cosets. 0-based ordinals, ordinary composition.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
#include <unordered_map>
#include <random>
#include <cstdint>
#include <string>
#include <fstream>
using namespace std;
using I=vector<int>;using U=uint64_t;
struct Mat{
 array<unsigned char,49>a{};
 static Mat one(){Mat m;for(int i=0;i<7;i++)m.a[8*i]=1;return m;}
 Mat operator*(const Mat&b)const{
 Mat c;for(int i=0;i<7;i++)for(int j=0;j<7;j++){
 int s=0;for(int k=0;k<7;k++)s+=a[i*7+k]*b.a[k*7+j];c.a[i*7+j]=s%11;}return c;}
 bool operator==(const Mat&b)const{return a==b.a;}
 U hash()const{U t=0;for(int i=0;i<21;i++)t=t*11+a[i];return t;}
 static vector<Mat> gens(){
 Mat y,z;for(int i=0;i<7;i++)y.a[7*i+(i+1)%7]=1;
 int w[]={-3,2,-1,-1,-3,-1,-3,-2,1,1,3,1,3,3,-1,-1,-3,-1,-3,-3,2,-1,-3,-1,-3,-3,2,-1,-3,-1,-3,-3,2,-1,-1,1,3,3,-2,1,1,3,3,3,-2,1,1,3,1};
 for(int i=0;i<49;i++)z.a[i]=(w[i]+11)%11;return {y,z};}
};
template<int N>struct Perm{
 array<unsigned char,N>a{};
 static Perm one(){Perm m;iota(m.a.begin(),m.a.end(),0);return m;}
 Perm operator*(Perm b)const{for(auto&x:b.a)x=a[x];return b;}
 bool operator==(const Perm&b)const{return a==b.a;}
 U hash()const{U t=0;for(int i=0;i<min(15,N);i++)t=t*41+a[i];return t;}
 void cyc(I v){for(int i=0;i<v.size();i++)a[v[i]-1]=v[(i+1)%v.size()]-1;}
 static vector<Perm> gens(){
 Perm x=one(),y=x;
 if(N==11){x.cyc({2,10});x.cyc({4,11});x.cyc({5,7});x.cyc({8,9});y.cyc({1,4,3,8});y.cyc({2,5,6,9});}
 return {x,y};}
};
template<class T>struct Hasher{size_t operator()(const T&x)const{return x.hash();}};
template<class T>struct Group{
 vector<T> g;unordered_map<T,int,Hasher<T>>id;I cell,rep,sub,inside;int ord;
 Group(int n):ord(n){
 g.reserve(n);id.reserve(n);auto gens=T::gens();
 auto add=[&](T a){if(id.emplace(a,int(g.size())).second)g.push_back(a);};
 add(T::one());for(int i=0;i<g.size();i++){for(auto x:gens)add(g[i]*x);assert(g.size()<=n);}
 assert(g.size()==n);
 }
 int mul(int a,int b)const{return id.at(g[a]*g[b]);}
 I cyc(int t){I s{0};for(int i=t;i;i=mul(i,t))s.push_back(i);return s;}
 int first(int p){for(int x=1;x<ord;x++)if(cyc(x).size()==p)return x;return -1;}
 void init(int p){
 sub=cyc(first(p));if(p==9&&sub.size()!=9)abort();
 }
 void cells(){
 cell.assign(ord,-2);rep.clear();inside.clear();
 for(int i=0;i<ord;i++)if(cell[i]==-2){
 I v;for(auto a:sub){int t=mul(a,i);for(auto b:sub)v.push_back(mul(t,b));}
 sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 int k=-1;if(v.size()==sub.size()*sub.size()){k=rep.size();rep.push_back(i);}else{
 assert(v.size()==sub.size());inside.insert(inside.end(),v.begin(),v.end());}
 for(int j:v){assert(cell[j]==-2);cell[j]=k;}
 }
 cerr<<"order "<<ord<<" sub "<<sub.size()<<" first "<<sub[1]<<" inside "<<inside.size()<<" cells "<<rep.size()<<"\n";
 }
 int prod(int a,int h,int b)const{return cell[id.at(g[rep[a]]*g[sub[h]]*g[rep[b]])];}
};
