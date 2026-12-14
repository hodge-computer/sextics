// Arithmetic in F25=F5[t]/(t^2-2), encoded by a+5b for a+bt.
#include <cstdlib>
#include <cstdio>
#include <algorithm>
#include <cassert>
#include <atomic>
#include <thread>
#include <vector>
#include "data.inc"
using B = unsigned char;
B minusF[25][25], plusF[25][25], timesF[25][25], recip[25], power[48];
void fields(){
 for(int i=0;i<25;i++)for(int j=0;j<25;j++){
   int a=i%5,b=i/5,c=j%5,d=j/5;
   plusF[i][j]=(a+c)%5+5*((b+d)%5);
   minusF[i][j]=(a+5-c)%5+5*((b+5-d)%5);
   timesF[i][j]=(a*c+2*b*d)%5+5*((a*d+b*c)%5);
   if(timesF[i][j]==1)recip[i]=j;
 }
 for(int i=1;i<25;i++)assert(recip[i]);
 power[0]=1; for(int i=1;i<48;i++)power[i]=timesF[power[i-1]][7];
 assert(power[24]==1&&power[12]==4&&power[8]!=1);
}
inline bool allowed(const B*p,const B*q){
 // Add rows in order. Reject immediately on a fifth independent row.
 B M[6][6],pivots=0;
 int rank=0;
 for(int i=0;i<12;i++){
   B x[6];
   switch(i){
#include "eval.inc"
   default:std::abort();
   }
   for(int j=0;j<6;j++)if(x[j]){
     B scale=x[j];
     if(!(pivots&(1<<j))){
       if(++rank>4)return false;
       pivots|=1<<j;
       for(int k=j+1;k<6;k++)M[j][k]=timesF[recip[scale]][x[k]];
       break;
     }
     for(int k=j+1;k<6;k++)x[k]=minusF[x[k]][timesF[scale][M[j][k]]];
   }
 }
 return true;
}
#include "joins.inc"
#include <array>
#include <cstdint>
#include <fstream>
using Point=std::array<B,9>;
const int keys=24*24*24*24*24;
int code(const Point &v,int off){
 int key=0;
 for(int k=0;k<5;k++){
  int w=0;for(int j=0;j<9;j++)w+=KEY[k][off+j]*v[j];
  key=key*24+((off?552-w%24:w)%24);
 }
 return key;
}
std::vector<Point> pts;
std::vector<int> head(keys,-1),nxt,keysB;
std::atomic<int> idx{0};
std::atomic<int64_t> joint{0},full{0},stable{0};
void worker(){
 int64_t n=0,r=0,s=0;
 for(;;){
   int i=idx.fetch_add(256);if(i>=int(pts.size()))break;
   for(int k=i;k<std::min(i+256,int(pts.size()));k++){
     const auto &y=pts[k];
     for(int j=head[keysB[k]];j>=0;j=nxt[j]){
       n++;
       const auto &x=pts[j];
       int v[13];
       for(int u=0;u<13;u++){
         int w=0;for(int h=0;h<9;h++)w+=MAP[u][h]*x[h]+MAP[u][9+h]*y[h];
         v[u]=w%24;
       }
       B p[N],q[N]={};
       for(int a=0;a<N;a++){
         int w=E[a][13];for(int h=0;h<13;h++)w+=E[a][h]*v[h];
         p[a]=w%24;
       }
       if(!allowed(p,q))continue;
       r++;
       bool ok=true;char st[14]={};
       for(int h=0;h<13;h++){ok&=v[h]%6==0;st[h]='A'+v[h];}
       if(ok)s++;
       printf("%s %s\n",ok?"old":"hit",st);
     }
   }
 }
 joint+=n;full+=r;stable+=s;
}
int main(int argc,char**argv){
 fields();assert(argc>=3);
 for(int i=2;i<argc;i++){
   std::ifstream in(argv[i],std::ios::binary|std::ios::ate);
   assert(in.good()&&in.tellg()%9==0);
   int64_t length=in.tellg();in.seekg(0);
   auto k=pts.size();
   pts.resize(k+length/9);
   in.read((char*)(pts.data()+k),length);assert(in.good());
 }
 assert(!pts.empty());
 nxt.resize(pts.size());keysB.resize(pts.size());
 for(int i=0;i<int(pts.size());i++){
   auto &v=pts[i];
   for(auto c:v)assert(c<24);
   int key=code(v,0);
   nxt[i]=head[key];head[key]=i;keysB[i]=code(v,9);
 }
 long long testCount=0;
 std::vector<int> sizes(keys);
 for(int k=0;k<keys;k++)for(int a=head[k];a>=0;a=nxt[a])sizes[k]++;
 for(int k:keysB)testCount+=sizes[k];
 fprintf(stderr,"records %zu candidate joins %lld\n",pts.size(),testCount);
 std::vector<std::thread> threads;
 for(int i=0;i<atoi(argv[1]);i++)threads.emplace_back(worker);
 for(auto&t:threads)t.join();
 assert(joint==testCount);
 fprintf(stderr,"passing %lld stable %lld\n",(long long)full.load(),(long long)stable.load());
}
