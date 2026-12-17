#pragma once
#include "board.h"
// Plan 0: send X to new fields while X sends O back to the opening field.
// Plan 1: repeat with the last remaining field. Plan 2: keep X in a pair.
// Plan 3: scored fallback. None of these rules exclude any X move.
struct Plan{
 int phase=0,p=-1,q=-1;
 bool operator==(const Plan&)const=default;
};
int lastc(int a){return a==4?0:4;}
int ring(const Board& s,int a,int avoid){
 constexpr int order[]={8,7,6,2,5,3,1,0,4};
 for(int f:order)if(f!=avoid && (s.avail(a)>>f&1))return f;
 return avoid;
}
Plan adjust(const Board& s,int m,Plan pl){
 // s is the position after move m by X.
 int f=m/9,j=m%9;
 if(pl.phase==0 && s.t==1)pl.p=f;
 if(pl.phase<=1 && j!=pl.p)pl={2,j,pl.p};
 return pl;
}
int prescribed(const Board& s,Plan pl){
 int f=s.active;
 if(pl.phase<=1)return cell(pl.p,ring(s,pl.p,pl.phase==0?lastc(pl.p):pl.q));
 if(pl.phase==2&&f!=9){
   if(s.avail(f)>>pl.p&1)return cell(f,pl.p);
   if(s.avail(f)>>pl.q&1)return cell(f,pl.q);
 }
 return -1;
}
Plan advance(const Board& s,int m,Plan pl){
 // s is after O move.
 if(pl.phase==0 && !s.avail(pl.p))return {1,m%9,pl.p};
 if(pl.phase==1 && !s.avail(pl.p))return {3};
 if(pl.phase==2 && !s.avail(pl.p)&&!s.avail(pl.q)) return {3};
 return pl;
}
int defense(const Board& s,int m,Plan pl){
 int j=m%9,f=m/9; auto u=s.play(m);
 if(win[u.wo])return 10000000;
 if(u.active==FREE)return -1000000;
 int danger=0,least=INF;
 int n[9];for(int i=0;i<9;i++)n[i]=u.cost(i);
 int cnt=0;
 for(int l:L){
  int v=0;for(int k=l;k;k&=k-1)v+=n[low(k)];
  if(v<least){least=v;cnt=1;}else if(v==least)cnt++;
  if((l>>j&1)&&n[j]&&v<INF)danger+=6000/(1<<v);
 }
 int score=least*10000-cnt*25-danger*3;
 score+=u.own(f)==2?20:0;
 score+=pc(u.o[f]);
 score+=(f==j?17:0);
 score+=!s.x[j]?100:0;
 score+=s.own(j)?220:0;
 score+=pc(s.o[j])*7;
 return score;
}
int single(const Board& s,Plan pl){
 int m=prescribed(s,pl);
 if(m>=0 && s.legal(m))return m;
 int v=-2000000,best=-1;
 for(int d:Moves(s)){
  int a=defense(s,d,pl);
  if(a>v){best=d;v=a;}
 }
 return best;
}
