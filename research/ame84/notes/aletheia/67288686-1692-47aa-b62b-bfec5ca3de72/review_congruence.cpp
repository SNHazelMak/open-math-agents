#define main draft_cubic_main
#include "cubic.cpp"
#undef main

int residue(const Frame &w) {
    Solver s;
    U cols[16], marks[16], ker[5]={}, rep[5]={};
    int nfree=columns(w, cols, marks);
    assert(nfree==12);
    for (U j=0; j<16; j++) {
        U x=cols[j], y=1u<<j;
        while (x) {
            U p=top(x);
            if (!ker[p]) {ker[p]=x; rep[p]=y; break;}
            x^=ker[p]; y^=rep[p];
        }
        if (!x) s.image[marks[j]]=y;
    }
    for (U i=1; i<4096; i++) {
        U x=s.image[i]=s.image[i&-i]^s.image[i&(i-1)];
        if (__popcnt((x|x>>1)&0x5555)<=4) s.insert(basisrow[i]);
    }
    for (int i=0; i<78; i++) assert(s.piv[i].first()!=298);
    int r=0;
    for (int i=297; i>=0; i--) {
        if (s.piv[i].first()==298) {
            if (r==20) return 2;
            s.freevars[i]=W(1)<<(r++);
        } else s.freevars[i]=s.eval(s.piv[i]);
    }
    W groupXor[256]={};
    vector<pair<U,W>> tests;
    for (U i=1; i<4096; i++) {
        U f=(U)s.eval(basisrow[i]);
        if (!f) continue;
        U x=s.image[i], mask=(x|x>>1)&0x5555, key=0;
        for (U j=0; j<8; j++) key|=((mask>>(2*j))&1)<<j;
        assert(__popcnt(key)>=5);
        groupXor[key]^=f;
        tests.emplace_back(key,f);
    }
    Basis ps;
    for (U key=0; key<256; key++)
        if (groupXor[key]) ps.add(groupXor[key]);
    vector<U> candidates{0};
    for (int i=0; i<r; i++) if (!ps.b[i]) {
        U v=1u<<i;
        for (int j=i+1; j<r; j++)
            v|=(__popcnt64(v&ps.b[j])%2)<<j;
        size_t n=candidates.size();
        for (size_t j=0; j<n; j++) candidates.push_back(v^candidates[j]);
    }
    for (U x:candidates) if (x) {
        U count[256]={};
        bool ok=true;
        for (auto [k,v]:tests) if (__popcnt64(v&x)&1) {
            int n=__popcnt(k);
            if (++count[k]>(n<=6?16u:n==7?48u:304u)) {ok=false; break;}
        }
        for (U n:count) if (n%4) {ok=false; break;}
        if (ok) return 1;
    }
    return 0;
}

int main() {
    prepare(); formtables();
    auto f=load("unresolved4.bin");
    int n=(int)f.size(), hist[3]={};
    vector<B> outcomes(n);
    #pragma omp parallel for schedule(dynamic,8)
    for (int i=0; i<n; i++) outcomes[i]=(B)residue(f[i]);
    FILE *out=nullptr;
    fopen_s(&out,"review_unresolved4.bin","wb");
    assert(out);
    for (int i=0; i<n; i++) {
        hist[outcomes[i]]++;
        if (outcomes[i] && fwrite(f[i].data(),8,1,out)!=1) return 1;
    }
    fclose(out);
    printf("additional exclusions %d; passing %d; skipped %d\n",hist[0],hist[1],hist[2]);
}
