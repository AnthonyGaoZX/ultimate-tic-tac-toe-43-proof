#define UT3_LIBRARY
#include "solve.cpp"
#include <iostream>
int main(){
 cap=500000; setup();
 int limit,n;
 while(cin>>limit>>n){
  Board s;
  for(int i=0;i<n;i++){
    int m;cin>>m;if(!s.legal(m))return 2;
    s=s.play(m);
  }
  cout<<int(s.active)<<' '<<win[s.wx]+2*win[s.wo]<<' '<<s.need()<<' '<<s.need(true);
  int p;
  Key k=s.canonical(p);
  cout<<' '<<perm[p][s.active]+0;
  for(int i=0;i<9;i++)cout<<' '<<((k.v[i/3]>>(20*(2-i%3)))&1048575);
  for(int f=0;f<9;f++)cout<<' '<<(s.x[f]+(s.o[f]<<9)+(s.own(f)<<18));
  if(limit>0){
   tt.clear(); visits=0;H=limit;
   cout<<' '<<int(!delay(s,{3}));
  }
  cout<<'\n';
 }
}
