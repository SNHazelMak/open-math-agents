// A separate implementation: identify a coset by its least integer and
// bucket the weight-four words by coset before checking the root rules.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int N = 65536;
int support[N], indexOf[256], complement[70];
vector<int> masks, exact[126], low;

void generate(int left, int lo, int m) {
    if (!left) {
        indexOf[m] = int(masks.size());
        masks.push_back(m);
    } else {
        for (int i=lo; i<8; ++i) generate(left-1,i+1,m | (1<<i));
    }
}

void init() {
    generate(4,0,0);
    generate(5,0,0);
    for (int t=0;t<70;++t) complement[t]=indexOf[255^masks[t]];
    for (int x=1;x<N;++x) {
        int k=0;
        for (int i=0;i<8;++i) if ((x>>(2*i))&3) {
            ++k;
            support[x] |= 1<<i;
        }
        if (k<4) low.push_back(x);
        if (k==4 || k==5) exact[indexOf[support[x]]].push_back(x);
    }
}

// Only rep[x] indexes the live bit. The zero coset always comes first.
int rep[N];
bool live[N];
vector<int> groups[N], reps, domain[126];

bool compatible(int r) {
    int byMask[70]={};
    int diagonals[16], count=0;
    for (int group : {0,r}) {
        for (int a:groups[group]) {
            int i=indexOf[support[a]];
            if (byMask[i]) return false;
            byMask[i]=a;
            if (int b=byMask[complement[i]]) {
                int diag=a^b;
                if (find(diagonals,diagonals+count,diag)!=diagonals+count) return false;
                assert(count<16);
                diagonals[count++]=diag;
            }
        }
        if (!r) break;
    }
    return true;
}

bool allowed(int x) {return live[rep[x]];}
bool quota(int x, int t) {
    int n=0;
    for (int a:domain[t])
        if (allowed(a) && allowed(a^x) && ++n==(t<70?1:2)) return true;
    return false;
}

bool pairOK(int x, int t) {
    bool four=t<70;
    const auto &other=domain[four?complement[t]:t];
    for (int a:domain[t]) if (allowed(a) && allowed(a^x)) {
        for (int b:other) {
            if (!four && b>=a) break;
            if (allowed(a^b) && allowed(b) && allowed(b^x) &&
                (!four || allowed(x^a^b))) return true;
        }
    }
    return false;
}

void domains(int n) {
    for (int t=0;t<n;++t) {
        domain[t].clear();
        copy_if(exact[t].begin(),exact[t].end(),back_inserter(domain[t]),allowed);
    }
}

string check(const vector<int>& p, int &round) {
    reps.clear();
    fill_n(rep,N,-1);
    for (int x=0;x<N;++x) if (rep[x]<0) {
        reps.push_back(x);
        for (int a:p) rep[x^a]=x;
        live[x]=true;
        groups[x].clear();
    }
    assert(reps.size()*p.size()==N);
    for (int a:low) live[rep[a]]=false;
    assert(allowed(0));
    for (int i=0;i<70;++i)
        for (int a:exact[i]) groups[rep[a]].push_back(a);
    for (int x:reps)
        if (live[x] && !groups[x].empty()) live[x]=compatible(x);
    if (!live[0]) return "review";
    domains(70);
    for (int t=0;t<70;++t)
        if (t<complement[t] && !pairOK(0,t))
            return "initial:empty_rectangle_"+to_string(t+1);
    int stages=p.size()>=8?2:1;
    for (int stage=0;stage<stages;++stage) {
        string prefix=stage?"paired:":"quota:";
        while (true) {
            ++round;
            domains(126);
            vector<int> order(126);
            iota(order.begin(),order.end(),0);
            for (int t:order) {
                size_t needed=t<70?1:2;
                if (domain[t].size()<needed) return prefix+"empty_domain_"+to_string(t+1);
                if (p.size()==16 && domain[t].size()==needed)
                    for (int a:domain[t]) if (rep[a]) return prefix+"fifth_period_"+to_string(t+1);
            }
            stable_sort(order.begin(),order.end(),[](int i,int j){
                return domain[i].size()<domain[j].size();
            });
            bool changed=false;
            for (int x:reps) if (live[x]) {
                for (int t:order) if (!quota(x,t)) {
                    assert(x!=0);
                    live[x]=false;
                    break;
                }
                if (stage && live[x]) for (int t:order) {
                    if (domain[t].size()>12) break;
                    if (!pairOK(x,t)) {
                        if (!x) return prefix+"no_pair_"+to_string(t+1);
                        live[x]=false;
                        break;
                    }
                }
                changed |= !live[x];
            }
            if (!changed) break;
        }
    }
    return "open";
}

int main(int argc,char** argv) {
    init();
    string key;
    int d;
    while (cin>>key>>d) {
        vector<int> p{0};
        for (int i=0;i<d;++i) {
            int a;
            cin>>a;
            for (int j=0;j<(1<<i);++j) p.push_back(p[j]^a);
        }
        int round=0;
        string result=check(p,round);
        cout<<key<<" "<<result<<" "<<round<<"\n";
        if (argc==2) {
            assert(result=="open");
            ofstream f(argv[1],ios::binary);
            for (int x=0;x<N;++x) f.put(allowed(x)?1:0);
            assert(f.good());
        }
    }
}
