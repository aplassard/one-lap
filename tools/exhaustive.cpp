// Independent brute force: visit all local maps, pairings and starting ports.
// No assumptions about degrees or switch labels. Tested with g++ 14, C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <numeric>
#include <vector>
using namespace std;
using Map = array<int,8>;
vector<Map> pairings;
void pairUp(int n, Map m){
    int a=0;
    while(a<n && m[a]!=-1) ++a;
    if(a==n){pairings.push_back(m); return;}
    for(int b=a+1;b<n;b++) if(m[b]==-1){
        m[a]=b; m[b]=a; pairUp(n,m); m[a]=m[b]=-1;
    }
}
bool brute(int n,const Map &f) {
    for(const Map &m: pairings) {
        // All members of a cycle have the same set of covered tracks.
        // Skipping previously explored states excludes transients.
        unsigned checked=0;
        for(int s=0;s<n;s++) {
            if((checked>>s)&1u) continue;
            unsigned visited=0;
            int p=s;
            while(!((checked>>p)&1u)) {
                checked|=1u<<p; visited|=1u<<p;
                p=m[f[p]];
            }
            if(!((visited>>p)&1u)) continue;
            int q=p;
            unsigned ends=0;
            do {ends|=(1u<<q)|(1u<<m[q]); q=m[f[q]];} while(q!=p);
            if(ends==(1u<<n)-1) return true;
        }
    }
    return false;
}
bool criterion(int n, const Map& f, bool& local){
    Map incoming{};
    for(int i=0;i<n;++i)incoming[f[i]]++;
    int leaves=0,cycles=0;
    unsigned seen=0,targets=0;
    local=true;
    for(int i=0;i<n;++i) if(!incoming[i]) {
        leaves++;
        if((targets>>f[i])&1u) local=false;
        targets|=1u<<f[i];
        for(int p=i; !((seen>>p)&1u); p=f[p])seen|=1u<<p;
    }
    for(int i=0;i<n;++i) if(!((seen>>i)&1u)) {
        cycles++;
        for(int p=i;!((seen>>p)&1u);p=f[p])seen|=1u<<p;
    }
    return n>0 && n%2==0 && local && leaves+cycles<=n/2+(leaves==0);
}
int main(int argc,char**argv){
    int maxN=(argc>1)?atoi(argv[1]):6;
    if(maxN<1 || maxN>8) return 2;
    ofstream bits;
    if(argc>2) {bits.open(argv[2], ios::binary); if(!bits) return 3;}
    cout<<"ports,maps,pairings_per_map,successful_maps,no_uturn_maps,successful_no_uturn,local_but_fail,disagreements"<<endl;
    for(int n=1;n<=maxN;n++) {
        Map m{};m.fill(-1);pairings.clear();pairUp(n,m);
        long total=1;
        for(int i=0;i<n;i++) total*=n;
        vector<unsigned char> answers(total);
        long success=0,nofix=0,nofixok=0,localfailed=0,bad=0;
        #pragma omp parallel for reduction(+:success,nofix,nofixok,localfailed,bad) schedule(dynamic,4096)
        for(long k=0;k<total;k++){
            Map f{};long x=k;bool free=true;
            for(int i=0;i<n;i++){f[i]=x%n; x/=n;free &= f[i]!=i;}
            bool local;
            bool a=criterion(n,f,local), b=brute(n,f);
            answers[k]=static_cast<unsigned char>(b);
            bad+=a!=b;success+=b;nofix+=free;nofixok+=free&&b;
            localfailed+=local&&!b&&n%2==0;
        }
        cout<<n<<","<<total<<","<<pairings.size()<<","<<success<<","<<nofix<<","<<nofixok<<","<<localfailed<<","<<bad<<endl;
        if(bad) return 1;
        if(bits.is_open()){bits.write(reinterpret_cast<const char*>(answers.data()),total); if(!bits) return 4;}
    }
}
