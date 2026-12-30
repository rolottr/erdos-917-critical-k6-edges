#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

using namespace std;
using Wide = __int128_t;
using Edge = pair<int,int>;

void ensure(bool ok) {
    if (!ok) {
        cerr << "comparison invariant failed\n";
        exit(1);
    }
}

void number(Wide value) {
    if (value >= 10) number(value / 10);
    cout << char('0' + value % 10);
}

// Enumerate partitions into independent sets in descending saturation order.
bool paint(vector<unsigned> &adj, unsigned left, array<unsigned,6> &parts, int limit) {
    if (!left) return true;
    int x = -1, best = -1;
    for (unsigned active = left; active; active &= active - 1) {
        int i = countr_zero(active);
        int score = popcount(adj[i] & left);
        for (auto mask : parts) if (mask & adj[i]) score += 32;
        if (score > best) { best = score; x = i; }
    }
    unsigned bit = 1u << x;
    for (int c = 0; c < limit; ++c) {
        if (parts[c] & adj[x]) continue;
        parts[c] |= bit;
        if (paint(adj, left ^ bit, parts, limit)) return true;
        parts[c] ^= bit;
        if (!parts[c]) break;
    }
    return false;
}

void graph(int n) {
    int m = n % 2 ? n - 5 : n;
    int half = m / 2;
    if (half % 2 == 0) --half;
    vector<unsigned> adj(n);
    vector<Edge> edges;
    for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
        bool include;
        if (j >= m) include = i >= m || (i == 0 && j > m) || (i == 1 && j == m);
        else if (i == 0 && j == 1 && m < n) include = false;
        else if (i < half && j >= half) include = true;
        else include = j-i == 1 || j-i+1 == (i < half ? half : m-half);
        if (!include) continue;
        edges.emplace_back(i,j);
        adj[i] |= 1u << j;
        adj[j] |= 1u << i;
    }
    unsigned all = (1u << n) - 1;
    auto possible = [&](unsigned mask, int k) {
        array<unsigned,6> parts{};
        return paint(adj, mask, parts, k);
    };
    ensure(!possible(all,5) && possible(all,6));
    for (int i = 0; i < n; ++i) ensure(possible(all ^ (1u<<i),5));
    cout << "[" << n << ",[";
    bool first = true;
    for (auto [i,j] : edges) {
        if (!first) cout << ',';
        first = false;
        cout << '[' << i << ',' << j << ']';
        adj[i] ^= 1u << j;
        adj[j] ^= 1u << i;
        ensure(possible(all,5));
        adj[i] ^= 1u << j;
        adj[j] ^= 1u << i;
    }
    cout << "]," << edges.size() << ',' << n << ",true]";
}

void bipartite() {
    int connected=0, intact=0, splits=0;
    for (int code=0; code<512; ++code) {
        for (int skip=-1; skip<6; ++skip) {
            array<int,6> roots = {0,1,2,3,4,5};
            for (int i=0; i<9; ++i) if ((code>>i)&1) {
                int a=i%3, b=3+i/3;
                if (a==skip || b==skip) continue;
                int label=roots[b];
                for (int &r : roots) if (r==label) r=roots[a];
            }
            int components=int(set<int>(roots.begin(), roots.end()).size())-(skip>=0);
            if (skip<0) {
                if (components>1) break;
                ++connected;
            } else {
                if (components==1) ++intact;
                int a=(skip+1)%3+3*(skip/3), b=(skip+2)%3+3*(skip/3);
                if (roots[a]!=roots[b]) splits+=1<<(components-1);
            }
        }
    }
    cout << "],[" << connected << ',' << intact << ',' << splits << "],";
}

void paths() {
    int total=0, doubled=0;
    for (int graph=0; graph<16; ++graph) {
        vector<vector<int>> adj(4);
        for (int i=0; i<4; ++i) if ((graph>>i)&1) {
            adj[i%2].push_back(2+i/2);
            adj[2+i/2].push_back(i%2);
        }
        auto common = [&](int a, int b, int parity) {
            int mask=15;
            bool exists=false;
            auto dfs = [&](auto &visit, int x, int used, int phase) -> void {
                if ((b&(1<<x)) && phase==parity) {
                    exists=true;
                    mask &= used;
                }
                for (int y : adj[x]) if (!(used&(1<<y)))
                    visit(visit, y, used|(1<<y), 1-phase);
            };
            for (int x=0; x<4; ++x) if (a&(1<<x)) dfs(dfs,x,1<<x,0);
            return exists ? mask : -1;
        };
        for (int a=0; a<16; ++a) if (common(a,a,1)<0)
            for (int b=0; b<16; ++b) for (int p=0; p<2; ++p) {
                int mask=common(a,b,p);
                if (mask<0 || !(mask&a)) continue;
                ensure(has_single_bit(unsigned(mask&a)));
                ++total;
                if ((mask&b) && common(b,b,1)<0) ++doubled;
            }
    }
    cout << '[' << total << ',' << doubled << "],";
}

long long cases=0;
Wide smallest = 10000000;
void scalar(Wide t, Wide u, Wide v, Wide b) {
    // Continuous three-color optimum by projection onto z >= b.
    Wide z6 = max(6*b, 2*t);
    Wide p6 = (6*t-z6)/2;
    Wide total = 36*(t*t + 2*t*u) + 2*z6*p6 + p6*p6;
    total += 18*(t*t+b*b);
    Wide difference = 36*(3*t+u)*(3*t+u) - 4*total - min(36*(u-v)*(u-v),9*u*u);
    ensure(52*difference >= 144*t*t);
    if (t==26) smallest=min(smallest,difference);
    ++cases;
}

int main() {
    cout << "[[";
    for (int n=6; n<=17; ++n) {
        if (n<10 && (n&1)) continue;
        if (n>6) cout << ',';
        graph(n);
    }
    cout << "],[";
    for (long long m : {100LL,10000LL,100000000LL,1000000000000LL})
        for (int r=0; r<4; ++r) {
            if (m!=100 || r) cout << ',';
            Wide h=(m+r-5*(r%2))/2;
            number((h+1)*(h+1)-1-(h%2==0)+14*(r%2));
        }
    bipartite();
    paths();
    for (int u=26; u<=78; ++u)
        for (int v=0; v<=u; ++v)
            for (int b=0; b<=min(26,v/2); ++b) scalar(26,u,v,b);
    for (long long t : {3LL,17LL,1000LL,1000000LL,1000000000000LL})
        for (auto b : set<long long>{0,t/3,t/3+1,5*t/13,t/2,(t+1)/2,t})
            for (auto u : set<long long>{max(t,2*b),max(4*t/3,2*b),max(t,4*b),100*t})
                for (auto v : set<long long>{2*b,max(u/2,2*b),u}) scalar(t,u,v,b);
    long long d=144*26*26;
    ensure(smallest>0 && d%smallest==0);
    long long q=d/smallest, den=2*128*128*q, num=2*128*128-513*q;
    long long g=gcd(num,den);
    cout << cases << ",\"1/" << q << "\",\"" << num/g << "/" << den/g << "\"]\n";
}
