// Independent C++20 reader for an UNCOMPRESSED UT3D1 stream.
// No game or search headers. Each field is a 9-digit base-3 integer plus
// the first owner's digit. Recursion always proceeds in canonical coordinates.
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
#include <unordered_set>
#include <vector>

namespace independent {
using std::array;
using std::string;
using Index = std::uint16_t;
constexpr unsigned pow3[]={1,3,9,27,81,243,729,2187,6561,19683};
constexpr int ways[8][9]={
 {0,1,2,3,4,5,6,7,8}, {2,1,0,5,4,3,8,7,6},
 {6,7,8,3,4,5,0,1,2}, {8,7,6,5,4,3,2,1,0},
 {0,3,6,1,4,7,2,5,8}, {2,5,8,1,4,7,0,3,6},
 {6,3,0,7,4,1,8,5,2}, {8,5,2,7,4,1,6,3,0}};
using Triple = array<int,3>;
std::vector<Triple> lines;
struct Local{
 int rank=0, open=0, needed=22;
 Index rotated[8]{};
 Index next[2][9]{};
};
Local table[59049];
void require(bool b,const char *message){ if(!b)throw std::runtime_error(message); }
int owner(int z){return z/19683;}
void initialize(){
 for(int a=0;a<3;a++){
  lines.push_back({3*a,3*a+1,3*a+2});
  lines.push_back({a,a+3,a+6});
 }
 lines.push_back({0,4,8}); lines.push_back({2,4,6});
 for(int z=0;z<59049;z++){
  Local& u=table[z];int w=owner(z),tile[9];
  u.rank=w<<18;
  for(int j=0;j<9;j++){
   tile[j]=z/pow3[j]%3;
   if(tile[j])u.rank|=1<<(j+9*(tile[j]-1));else u.open|=1<<j;
  }
  for(int p=0;p<8;p++){
   int r=w*19683;
   for(int j=0;j<9;j++)r+=tile[j]*pow3[ways[p][j]];
   u.rotated[p]=r;
  }
  if(w==1)u.needed=0;
  if(w==0)for(auto [a,b,c]:lines){
   if(tile[a]!=2&&tile[b]!=2&&tile[c]!=2)
    u.needed=std::min(u.needed,3-tile[a]-tile[b]-tile[c]);
  }
  for(int j=0;j<9;j++)if(!tile[j])for(int who=1;who<=2;who++){
    tile[j]=who;int win=w;
    if(!w)for(auto [a,b,c]:lines)if(tile[a]==who&&tile[b]==who&&tile[c]==who)win=who;
    u.next[who-1][j]=z+who*pow3[j]+(win-w)*19683;
    tile[j]=0;
  }
 }
}
struct Position{
 array<Index,9> cell{};
 int active=9;
 bool operator==(const Position&)const=default;
 int minX()const{
   int n[9];for(int i=0;i<9;i++)n[i]=table[cell[i]].needed;
   int ans=22;for(auto [a,b,c]:lines)ans=std::min(ans,n[a]+n[b]+n[c]);
   return ans;
 }
 int winner()const{
   for(auto [a,b,c]:lines){
    int w=owner(cell[a]);if(w && owner(cell[b])==w && owner(cell[c])==w)return w;
   }
   return 0;
 }
 Position add(int i,int j,int turn)const{
   require(i>=0&&i<9&&j>=0&&j<9&&(active==9||i==active),"wrong field");
   Index z=table[cell[i]].next[turn%2][j];
   require(z!=0,"already occupied");
   Position child=*this;child.cell[i]=z;
   child.active=table[child.cell[j]].open?j:9;
   return child;
 }
 Position canonical(int* orientation=nullptr)const{
   Position best=*this;if(orientation)*orientation=0;
   for(int p=1;p<8;p++){
     int a=active==9?9:ways[p][active];
     if(a>best.active)continue;
     Position candidate;candidate.active=a;
     for(int k=0;k<9;k++)candidate.cell[ways[p][k]]=table[cell[k]].rotated[p];
     bool use=(a<best.active);
     if(!use)for(int i=0;i<9;i++){
       int b=table[best.cell[i]].rank, c=table[candidate.cell[i]].rank;
       if(b!=c){use=c<b;break;}
     }
     if(use){best=candidate;if(orientation)*orientation=p;}
   }
   return best;
 }
};
struct Hasher{
 size_t operator()(const Position& p)const{
  std::uint64_t h=p.active+42;
  for(Index z:p.cell) h=h*0x100000001b3ULL+z;
  h^=h>>27;h*=0x9e3779b97f4a7c15ULL;return h^(h>>32);
 }
};
struct Ignore { void operator()(const Position&,int)const{} };
template<class Visitor=Ignore> class Verifier{
 Visitor observe;
 std::vector<unsigned char> bytes;
 size_t offset=0;
 bool lower;
 int bound;
 std::unordered_set<Position,Hasher> seen;
 size_t joins=0,edges=0,leaves=0,universal=0,extra=0,freeNodes=0;
 int read(){require(offset<bytes.size(),"missing data");return bytes[offset++];}
 bool cut(const Position& s,int t){
   int wanted=s.minX();
   int left=(bound-t+1)/2;
   if(wanted>left)return true;
   if(wanted<left||t%2||s.active==9)return false;
   // No assumed routing lemma. Actually try every possible first mark.
   for(int j=0;j<9;j++)if((table[s.cell[s.active]].open>>j)&1){
     Position next=s.add(s.active,j,t);
     if(next.minX()<=left-1)return false;
   }
   extra++;
   return true;
 }
 void visit(const Position& s,int t){
   int w=s.winner();
   if(lower){
     require(w!=1,"X wins within horizon");
     if(w==2||t>=bound||cut(s,t)){leaves++;return;}
   }else{
     require(w!=2&&t<=bound,"X failed");
     if(w==1){leaves++;return;}
     require(t<bound,"horizon reached with no X win");
   }
   Position k=s.canonical();
   if(!seen.insert(k).second){joins++;return;}
   freeNodes+=k.active==9;
   if((t%2==0)!=lower){
     int m=read();edges++;observe(k,m);
     visit(k.add(m/9,m%9,t),t+1);
   }else{
     universal++;observe(k,-1);
     array<int,9> masks{};
     for(int f=0;f<9;f++)if(k.active==9||k.active==f){
        int lo=read(),hi=read();
        masks[f]=lo+256*hi;
        require(masks[f]==table[k.cell[f]].open,"universal mask mismatch");
     }
     bool any=false;
     for(int f=0;f<9;f++)for(int j=0;j<9;j++)if((masks[f]>>j)&1){
       any=true; edges++;visit(k.add(f,j,t),t+1);
     }
     require(any,"empty node");
   }
 }
 public:
 void run(string path,string kind,int n,Position initial={},int ply=0,string expected=""){
  require((kind=="L"||kind=="U")&&n%2==1&&n>=1&&n<=81,"bad claim");
  lower=kind=="L";bound=n-2*lower;
  std::ifstream in(path,std::ios::binary);require(in.good(),"input unavailable");
  string header;std::getline(in,header);
  if(expected.empty())expected="UT3D1 "+kind+" "+std::to_string(n); require(header==expected,"bad header");
  bytes.assign(std::istreambuf_iterator<char>(in),std::istreambuf_iterator<char>());
  seen.reserve(std::min<size_t>(bytes.size(),27000000));
  visit(initial,ply);
  require(offset==bytes.size(),"trailing bytes");
  require(edges+1==seen.size()+joins+leaves,"visit count mismatch");
  std::cout<<"ACCEPT "<<kind<<" "<<n<<" expanded="<<seen.size()<<" universal="<<universal
   <<" edges="<<edges<<" joins="<<joins<<" leaves="<<leaves<<" extra_one_ply_checks="<<extra
   <<" free_choice_nodes="<<freeNodes<<std::endl;
 }
};
}
#ifndef ADDITIONAL_CHECKS
int main(int argc,char** argv){
 if(argc!=4){std::cerr<<"fastcheck raw_file L|U turn\n";return 1;}
 try{
  independent::initialize();
  independent::Verifier<> verifier;
  verifier.run(argv[1],argv[2],std::stoi(argv[3]));
 }catch(const std::exception& e){std::cerr<<"REJECT: "<<e.what()<<'\n';return 2;}
}
#endif
