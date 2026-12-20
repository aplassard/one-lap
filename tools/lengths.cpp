// Exhaustive no-U-turn comparison. Compile with C++17, optionally -fopenmp.
// Enumerate physical wirings and periodic orbits independently of matching.
#include <array>
#include <vector>
#include <iostream>
#include <cstdlib>

using Table = std::array<int,8>;
std::vector<Table> tracks;
void generate(Table m, int n) {
    int i=0;
    while (i<n && m[i]!=-1) ++i;
    if (i==n) { tracks.push_back(m); return; }
    for (int j=i+1;j<n;++j) if (m[j]==-1) {
        m[i]=j; m[j]=i;
        generate(m,n);
        m[i]=m[j]=-1;
    }
}

// Zero is reserved for impossible instances.
int shortest(const Table &f, int n) {
    int best=0;
    for (const auto &m : tracks) {
        unsigned done=0;
        for (int s=0;s<n;++s) {
            if ((done>>s)&1) continue;
            unsigned explored=0;
            int p=s;
            while (!((done>>p)&1)) {
                done|=1u<<p; explored|=1u<<p;
                p=m[f[p]];
            }
            if (!((explored>>p)&1)) continue;
            int q=p,len=0;
            unsigned hit=0;
            do {
                hit|=(1u<<q)|(1u<<m[q]);
                ++len;
                q=m[f[q]];
            } while (q!=p);
            if (hit==(1u<<n)-1 && (!best || len<best)) best=len;
            if (best==n/2) return best; // Each traversal uses one track.
        }
    }
    return best;
}

int predict(const Table &f, int n) {
    unsigned image=0,forced=0;
    for (int i=0;i<n;++i) image|=1u<<f[i];
    for (int i=0;i<n;++i) if (!(image>>i&1u)) {
        if (forced>>f[i]&1u) return 0;
        forced|=1u<<f[i];
    }
    int maximum=0;
    for (int mask=1; mask<(1<<n); ++mask) {
        int size=__builtin_popcount(mask);
        if (size<=maximum || 2*size>n) continue;
        int used=mask;
        bool disjoint=true;
        for (int i=0;i<n;++i) if (mask>>i&1) {
            if (used>>f[i]&1) {disjoint=false; break;}
            used|=1<<f[i];
        }
        if (disjoint) maximum=size;
    }
    return n-maximum;
}

int main(int argc,char **argv) {
    int limit=argc>1?std::atoi(argv[1]):6;
    if(limit<2 || limit>8) return 2;
    std::cout<<"ports,tables,impossible,once,one_extra,two_extra,three_extra,four_extra,disagreements"<<std::endl;
    for (int n=2;n<=limit;n+=2) {
        Table m{}; m.fill(-1); tracks.clear(); generate(m,n);
        long total=1,bad=0,hist[6]={};
        for(int i=0;i<n;++i) total*=n-1;
        #pragma omp parallel for reduction(+:bad,hist[:6]) schedule(dynamic,4096)
        for (long id=0;id<total;++id) {
            Table f{};
            long tmp=id;
            for (int i=0;i<n;++i) {
                int v=tmp%(n-1); tmp/=n-1;
                f[i]=v+(v>=i);
            }
            int len=shortest(f,n);
            ++hist[len?len-n/2+1:0];
            bad+=len!=predict(f,n);
        }
        std::cout<<n<<","<<total;
        for (auto x:hist) std::cout<<","<<x;
        std::cout<<","<<bad<<std::endl;
        if(bad) return 1;
    }
}
