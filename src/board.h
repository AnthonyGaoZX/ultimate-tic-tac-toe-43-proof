#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <vector>
#include <string>
#include <unordered_map>
using namespace std;
using U=unsigned long long;
using Mask=uint16_t;
constexpr int FREE=9, ALL=511, INF=40;
constexpr int L[8]={7,56,448,73,146,292,273,84};
static uint8_t win[512], req[512][512], perm[8][10];
static Mask tr[8][512];
inline int low(int b){return __builtin_ctz(b);}
inline int pc(int b){return __builtin_popcount(b);}
inline int cell(int f,int j){return f*9+j;}
inline int mapm(int p,int m){return cell(perm[p][m/9],perm[p][m%9]);}
inline void init(){
 for(int p=0;p<8;p++){
  for(int i=0;i<9;i++){
   int x=i%3,y=i/3;
   for(int j=0;j<p/2;j++){int t=x; x=2-y;y=t;}
   if(p&1)x=2-x;
   perm[p][i]=3*y+x;
  }
  perm[p][9]=9;
  for(int b=1;b<512;b++)tr[p][b]=tr[p][b&(b-1)]|(1<<perm[p][low(b)]);
 }
 for(int x=0;x<512;x++){
  for(int l:L)win[x]|=(x&l)==l;
  for(int y=0;y<512;y++){
   int v=INF;
   for(int l:L)if(!(y&l))v=min(v,3-pc(x&l));
   req[x][y]=v;
  }
 }
}
struct Key{
 U v[3]{};
 bool operator==(const Key& k)const{return v[0]==k.v[0]&&v[1]==k.v[1]&&v[2]==k.v[2];}
 bool operator<(const Key& k)const{
   for(int i=0;i<3;i++)if(v[i]!=k.v[i])return v[i]<k.v[i];
   return false;
 }
};
inline U mix64(U a){ a^=a>>30; a*=0xbf58476d1ce4e5b9ULL; a^=a>>27; a*=0x94d049bb133111ebULL;return a^(a>>31);}
struct Hash{size_t operator()(const Key& k)const{
 return mix64((k.v[0]*0x243f6a8885a308d3ULL)^(k.v[1]*0x13198a2e03707345ULL)^k.v[2]);
}};
struct Board{
 Mask x[9]{},o[9]{},wx=0,wo=0;
 uint8_t active=9,t=0;
 int avail(int f)const{return ALL^(x[f]|o[f]);}
 int fields()const{return active==9?ALL:(1<<active);}
 int own(int f)const{return (wx>>f&1)+2*(wo>>f&1);}
 bool legal(int m)const{return m>=0&&m<81&&(fields()>> (m/9)&1)&&(avail(m/9)>>(m%9)&1)&&!win[wx]&&!win[wo];}
 Board play(int m)const{
  Board s=*this;int f=m/9,j=m%9;
  Mask& b=(t&1?s.o:s.x)[f];
  b|=1<<j;
  if(!((wx|wo)>>f&1)&&win[b])(t&1?s.wo:s.wx)|=1<<f;
  s.t++;s.active=s.avail(j)?j:FREE;
  return s;
 }
 int cost(int f)const{return wx>>f&1?0:wo>>f&1?INF:req[x[f]][o[f]];}
 int need(bool routing=false)const{
  int n[9];
  for(int i=0;i<9;i++)n[i]=cost(i);
  int best=INF;
  for(int l:L){
   int a=low(l),b=low(l&(l-1)),c=31-__builtin_clz(l);
   int v=n[a]+n[b]+n[c];
   if(routing && !(t&1) && active<9 && (!(l>>active&1)||n[active]==0)) v++;
   best=min(best,v);
  }
  return best;
 }
 int earliest(bool routing=false)const{return win[wx]?t:t+2*need(routing)-!(t&1);}
 Key key(int p=0,bool merge=false)const{
  Key k;
  for(int f=0;f<9;f++){
   int h=perm[p][f],w=own(f);
   U a=merge&&w?(x[f]|o[f]):x[f],b=merge&&w?0:o[f];
   U pack=tr[p][a]|(U(tr[p][b])<<9)|(U(w)<<18);
   k.v[h/3]|=pack<<(20*(2-h%3));
  }
  k.v[0]|=U(perm[p][active])<<60;
  return k;
 }
 Key canonical(int& p,bool merge=false)const{
  Key best=key(0,merge);p=0;
  for(int i=1;i<8;i++){
   if(perm[i][active]>perm[p][active])continue;
   Key k=key(i,merge); if(k<best){best=k;p=i;}
  }
  return best;
 }
};
struct Moves{
 int m[81],n=0;
 void add(int c){m[n++]=c;}
 Moves()=default;
 explicit Moves(const Board& s){
  for(int fs=s.fields();fs;fs&=fs-1){
   int f=low(fs);
   for(int b=s.avail(f);b;b&=b-1)add(cell(f,low(b)));
  }
 }
 int* begin(){return m;}int* end(){return m+n;}
};
inline Board after16(int a,int c){
 Board s; s=s.play(10*a);
 for(int j=0;j<9;j++)if(j!=a&&j!=c){
  s=s.play(cell(a,j));s=s.play(cell(j,a));
 }
 return s.play(cell(a,c));
}
inline string fmt(int m){return string(1,'0'+m/9)+string(1,'0'+m%9);}
inline double now(){using namespace chrono;return duration<double>(steady_clock::now().time_since_epoch()).count();}
