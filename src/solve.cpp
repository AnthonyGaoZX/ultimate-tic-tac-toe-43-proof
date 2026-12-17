#include "policy.h"
#include <stdexcept>
#include <fstream>
#include <sstream>
// Solve "can O hold X off through H?" by binary alpha-beta.
// A return of 1 means a proved delay, 0 a forced X win. No incomplete
// node is recorded. History and heuristics affect only search order.
int H=41, altC=0;
U cap=20000000;
U visits=0,reused=0,cut=0,repairs=0,multi=0,alternative[85]{};
U level[85]{},retry[85]{};
int path[88]{};
double start;
constexpr int Universal=81, XWIN=82, EMITTED=128;
unordered_map<Key,uint8_t,Hash> tt;
int inverse[8];
string line(int n){
 string s;for(int i=0;i<n;i++){if(i)s+=" ";s+=fmt(path[i]);}return s;
}
void setup(){
 init();
 for(int p=0;p<8;p++)for(int q=0;q<8;q++){
  bool id=true;for(int i=0;i<9;i++)if(perm[q][perm[p][i]]!=i)id=false;
  if(id)inverse[p]=q;
 }
 start=now(); tt.max_load_factor(0.85);
 tt.reserve(min(cap,1000000ULL));
}
int preferred(const Board& s,Plan pl){
 if(pl.phase==0 && altC>=0 && s.avail(pl.p) && (s.avail(pl.p)>>altC&1) && altC!=pl.p)
   return cell(pl.p,ring(s,pl.p,altC));
 if(s.active==9){
   int best=-1,v=-1000;
   for(int f=0;f<9;f++)if(s.avail(f)>>f&1){
    int mask=0;for(int k=0;k<9;k++)mask|=(s.avail(k)>>f&1)<<k;
    if(mask==s.avail(f)){
     int rank=pc(mask)*100;
     for(int l:L)if((l>>f&1)&&!(s.wo&l))rank--;
     if(rank>v){v=rank;best=f;}
    }
   }
   if(best!=-1)return best*10;
 }
 return prescribed(s,pl);
}
Plan nextO(const Board& u,int d,Plan pl,int main){
 if(u.t>=2 && d/9==d%9 && u.t>16 && d==main && pl.phase>=2 && !u.avail(pl.q<0?d%9:pl.q))return {2,d%9,d%9};
 if(d!=main && pl.phase<=1)return {3};
 return advance(u,d,pl);
}
bool delay(const Board& s,Plan pl){
 visits++;
 if(win[s.wx])return false;
 if(win[s.wo]||s.t>=H||s.earliest(true)>H){cut++;return true;}
 int p;Key k=s.canonical(p);
 auto it=tt.find(k);
 if(it!=tt.end()){reused++;return it->second!=XWIN;}
 if(tt.size()>=cap||visits>cap*10)throw runtime_error("cap: "+line(s.t));
 level[s.t]++;
 int choice=XWIN;
 if(!(s.t&1)){
   choice=Universal;
   for(int m:Moves(s)){
     path[s.t]=m;
     Board u=s.play(m);
     if(!delay(u,adjust(u,m,pl))){choice=XWIN;break;}
   }
 }else{
   int first=preferred(s,pl);
   if(!s.legal(first))first=-1;
   auto attempt=[&](int m){
     path[s.t]=m;
     Board u=s.play(m);
     return delay(u,nextO(u,m,pl,first));
   };
   if(first>=0&&attempt(first))choice=mapm(p,first);
   else{
     int order[81],n=0;
     for(int m:Moves(s))if(m!=first)
       order[n++]=-defense(s,m,pl)*100+m;
     sort(order,order+n);
     for(int i=0;i<n;i++){
       int m=(order[i]%100+100)%100;
       if(i||first>=0){retry[s.t]++;multi++;}
       if(attempt(m)){
         if(i||first>=0){alternative[s.t]++;repairs++;}
         choice=mapm(p,m);break;
       }
     }
     if(!n&&first==-1)choice=Universal;
   }
 }
 tt.emplace(k,choice);
 if(tt.size()%2000000==0){
  printf("checkpoint %llu visited %llu time %.2f active path %s\n",(U)tt.size(),visits,now()-start,line(s.t).c_str());fflush(stdout);
 }
 return choice!=XWIN;
}
U emitted=0,leaves=0,edges=0,univ=0,joins=0;
void emit(const Board& s,FILE* out){
 if(win[s.wx])throw runtime_error("X win in defense");
 if(win[s.wo]||s.t>=H||s.earliest(true)>H){leaves++;return;}
 int p;Key k=s.canonical(p);
 auto& entry=tt.at(k);if(entry&EMITTED){joins++;return;}
 int choice=entry;entry|=EMITTED;emitted++;
 int inv=inverse[p];
 if(s.t&1){
   if(choice>=81||!s.legal(mapm(inv,choice)))throw runtime_error("invalid defense");
   fputc(choice,out);edges++;emit(s.play(mapm(inv,choice)),out);
 }else{
   if(choice!=Universal)throw runtime_error("unproven node");
   univ++;
   int f=perm[p][s.active];Moves ms;
   for(int i=0;i<9;i++)if(f==9||f==i){
     int b=tr[p][s.avail(perm[inv][i])];
     fputc(b&255,out);fputc(b>>8,out);
     for(;b;b&=b-1)ms.add(mapm(inv,cell(i,low(b))));
   }
   for(int m:ms){edges++;emit(s.play(m),out);}
 }
}
#ifndef UT3_LIBRARY
int main(int argc,char** argv){
 if(argc<5){puts("solve H cap root|<a>|<a>,<c> <output path or -> [forced moves as digit pairs...]");return 1;}
 H=atoi(argv[1]);cap=atoll(argv[2]); setup();
 string tag=argv[3]; Board s; Plan pl;altC=-1;
 if(tag!="root"){
   int a=atoi(argv[3]);
   if(tag.size()>1){altC=tag.back()-'0';s=after16(a,altC);pl={1,altC,a};}
   else{ s=s.play(10*a);pl={0,a,-1}; }
 }
 for(int i=5;i<argc;i++){
   int m=argv[i][0]=='-'?preferred(s,pl):cell(argv[i][0]-'0',argv[i][1]-'0');
   if(!s.legal(m))throw runtime_error("bad test move");
   path[s.t]=m;auto u=s.play(m);pl=(s.t&1)?nextO(u,m,pl,preferred(s,pl)):adjust(u,m,pl);s=u;
 }
 string result="unknown";
 try{
    result=delay(s,pl)?"DELAY":"WIN";
    if(result=="DELAY"&&string(argv[4])!="-"){
      if(s.t)throw runtime_error("non-root");
      FILE* out=fopen(argv[4],"wb");if(!out)throw runtime_error("cannot open");
      fprintf(out,"UT3D1 L %d\n",H+2);emit(s,out);
      if(ferror(out)||fclose(out))throw runtime_error("write failed");
      printf("DAG expanded=%llu universal=%llu edges=%llu leaves=%llu joins=%llu\n",emitted,univ,edges,leaves,joins);
    }
 }catch(const runtime_error& e){printf("error: %s\n",e.what()); result="unknown";}
 printf("tag=%s H=%d result=%s tt=%llu visits=%llu hits=%llu leaves=%llu alternatives=%llu repaired=%llu time=%.3fs\n",argv[3],H,result.c_str(),(U)tt.size(),visits,reused,cut,multi,repairs,now()-start);
 for(int i=0;i<=H;i++)if(level[i])printf("t=%d expanded=%llu retried=%llu repaired=%llu\n",i,level[i],retry[i],alternative[i]);
 return result=="unknown"?2:0;
}
#endif
