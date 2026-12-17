// PROOF.md. Replay one fixed defence for every X choice to 41 or 43.
// No cost bounds, symmetry, game solution files or early decisions by move ordering.
#include "board.h"
#include <stdexcept>
#include <iostream>
#include <sstream>
#include <unordered_set>

enum Phase { Begin, Row, Pair, Second, Exit, Hold, Spread, Five };
struct Plan {
  Phase phase=Begin;
  int a=9,b=9,c=9,k=9,mask=0;
  int id()const {return ((((phase*10+a)*10+b)*10+c)*10+k)*512+mask;}
};
int one(int mask){if(!mask)throw runtime_error("missing destination");return low(mask);}
int bit(int a){return 1<<a;}
bool line(int a,int b,int c){return win[bit(a)|bit(b)|bit(c)];}

int reply(const Board& z,int x,Plan& s){
  auto [mode,a,b,c,k,G]=s;
  const int i=x/9,j=x%9,f=z.active;
  auto available=[&](int r) {
    if(r>=9)throw runtime_error("unexpected free choice");
    return z.avail(r);
  };
  if(mode==Begin){
    s.a=a=i;
    if(i==j)mode=Row;
    else{mode=Pair;s.b=b=j;}
  }
  if(mode==Row){
    if(j==a){
      int U=available(a);
      if(!U){
        s={Hold,a,i,9,9,ALL^bit(a)^bit(i)};
        return 10*i;
      }
      int r=0;
      if(a!=4){
        int cand=ALL;
        for(int m:L)if(m&bit(a))cand&=~m;
        r=one(cand);
      }
      int firstRow=7;
      while(firstRow&(bit(a)|bit(r)))firstRow<<=3;
      int choices=U&firstRow;
      if(!choices)choices=U&~bit(r);
      s={Row,a};
      return cell(a,choices?low(choices):r);
    }
    b=j;
    mode=(!available(a)&&i==j)?Second:Pair;
  }
  int Z=ALL&~(bit(a)|bit(b));
  if(mode==Pair){
    s={Pair,a,b};
    if(available(f)&bit(b))return cell(f,b);
    if((Z&bit(f))&&(z.own(a)==2||!line(a,b,f))){
      bool last=true;
      for(int r=Z&~bit(f);r;r&=r-1)if(available(low(r))&bit(a))last=false;
      if(last){s={Exit,a,b,f};return 10*f;}
    }
    if(!available(a))s={Spread,a,b,9,9,Z};
    return cell(f,a);
  }
  if(mode==Second){
    if(j==b){
      int dest=available(b)&Z;
      if(dest){s={Second,a,b};return cell(b,one(dest));}
      s=a==4?Plan{Five,a,b}:Plan{Spread,a,b,9,9,Z};
      return cell(b,a);
    }
    s={Exit,a,b,j,i};
    return cell(j,i==j?b:j);
  }
  if(mode==Exit){
    if(f!=FREE){
      if(f==a||(i==c&&f==k))return cell(f,b);
      return cell(f,i);
    }
    int W=Z^bit(c);
    for(int r=W;r;r&=r-1){
      int p=low(r);
      if(line(a,b,p)||line(a,c,p)||line(b,c,p))continue;
      int common=available(b)&available(c)&(W^bit(p));
      s={Hold,a,b,9,9,common};
      return 10*p;
    }
    throw runtime_error("no admissible p");
  }
  if(mode==Hold){
    if(available(i))return cell(f,i);
    // The last exit does not receive its reverse. Start distribution immediately.
    mode=Spread;
  }
  if(mode==Spread){
    G&=~bit(i);
    s={Spread,a,b,9,9,G};
    if(f==FREE)return 10*one(G);
    if(G&bit(f))return 10*f;
    if(available(f)&G)return cell(f,one(available(f)&G));
    if(f==b&&pc(available(b))==1)return cell(b,one(available(b)));
    throw runtime_error("failed distribution");
  }
  if(mode==Five){
    if(!G)G=Z^bit(i==2?5:2)^bit(i==6?7:6);
    s={Five,a,b,9,9,G};
    return cell(f,one(available(f)&G));
  }
  throw runtime_error("phase");
}

struct Entry { Key key;int state;bool operator==(const Entry& e)const=default; };
struct EHash {size_t operator()(const Entry& e)const{return Hash{}(e.key)^mix64(e.state);}};
unordered_set<Entry,EHash> done;
int path[82],depth;
U actions,Osteps,positions,terminals[2],phases[8];
void visit(const Board& z,Plan s,int limit){
  if(win[z.wo]){terminals[0]++;return;}
  if(done.size()>32000000)throw runtime_error("memory limit");
  if(!done.insert({z.key(),s.id()}).second)return;
  phases[s.phase]++;
  positions++;
  for(int x:Moves(z)){
    path[z.t]=x;depth=z.t+1;
    Board y=z.play(x);
    if(win[y.wx])throw runtime_error("X wins");
    actions++;
    if(y.t==limit){terminals[1]++;continue;}
    Plan after=s;
    int o=reply(y,x,after);
    path[y.t]=o;depth=y.t+1;
    if(!y.legal(o))throw runtime_error("illegal O move");
    Osteps++;
    visit(y.play(o),after,limit);
  }
}
void oracle(){
  string line;
  while(getline(cin,line)){
    istringstream words(line);
    int x; Board z; Plan s;
    while(words>>x){
      if(!z.legal(x))throw runtime_error("bad sample");
      z=z.play(x);
      int o=reply(z,x,s);
      if(!z.legal(o))throw runtime_error("wrong test response");
      z=z.play(o);
      cout<<o<<" ";
    }
    cout<<"\n";
  }
}
int main(int argc,char**argv){
  try{
    init();
    string mode=argc>1?argv[1]:"all";
    if(mode=="oracle"){oracle();return 0;}
    U roots=0;
    double start=now();
    for(int m=0;m<81;m++){
      if(mode!="all"&&mode!="wrong"&&mode!=fmt(m))continue;
      double begin=now();U count=positions;
      done.clear();roots++;actions++;
      int limit=m==40?41:43;
      Board z=Board{}.play(m);Plan s;
      int o=reply(z,m,s);
      if(mode=="wrong")o=m;
      path[0]=m;path[1]=o;depth=2;
      if(!z.legal(o))throw runtime_error("illegal first response");
      Osteps++;
      visit(z.play(o),s,limit);
      cout<<"ACCEPT "<<fmt(m)<<" through "<<limit<<" positions "<<positions-count
          <<" seconds "<<now()-begin<<endl;
    }
    if(!roots||(mode=="all"&&roots!=81))throw runtime_error("missing root");
    cout<<"roots "<<roots<<" expanded "<<positions<<" X moves "<<actions<<" O moves "<<Osteps
        <<" O wins "<<terminals[0]<<" horizon "<<terminals[1]<<" stages";
    for(U k:phases)cout<<" "<<k;
    cout<<" seconds "<<now()-start<<endl;
  }catch(const exception& e){
    cerr<<"REJECT "<<e.what()<<" path";
    for(int i=0;i<depth;i++)cerr<<" "<<fmt(path[i]);
    cerr<<endl;return 2;
  }
}
