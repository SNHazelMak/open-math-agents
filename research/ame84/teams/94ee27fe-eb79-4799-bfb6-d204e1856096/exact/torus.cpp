// Howell insertion modulo a power of two, including annihilator rows.
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <cstdlib>

namespace {
using E = uint16_t;
using V = std::vector<E>;
struct Basis {
    int n, M, mask, rank=0, maxv=0;
    std::vector<V> row;
    Basis(int n, int M) : n(n), M(M), mask(M-1), row(n) {}
    int val(E x) {return x & -x;}
    int inverse(int a) {
        int v = a;
        for(int i=0;i<4;i++) v=(v*(2u-a*(uint32_t)v))&mask;
        return v;
    }
    bool insert(V v) {
        for(int j=0;j<n;j++){
            int a=v[j]&mask;
            if(!a)continue;
            int step=val(a);
            if(row[j].empty() || step<row[j][j]){
                int scale=inverse(a/step);
                for(int k=j;k<=n;k++) v[k]=(v[k]*(uint32_t)scale)&mask;
                bool fresh=row[j].empty();
                std::swap(v,row[j]);
                if(fresh) rank++;
                maxv=std::max(maxv,step);
                if(step>1){
                    V extra(n+1);
                    for(int k=j+1;k<=n;k++) extra[k]=(row[j][k]*(M/step))&mask;
                    if(!insert(std::move(extra)))return false;
                }
                if(fresh)return true;
                a=v[j]&mask;
            }
            int mul=a/row[j][j];
            for(int k=j+1;k<=n;k++) v[k]=(v[k]-mul*row[j][k])&mask;
        }
        return !(v[n]&mask);
    }
};
Basis* working=nullptr;
}

extern "C" __declspec(dllexport)
int torus_solve(int dim, int nrel, const int* rel, int* info) {
    const int n=1<<dim, M=4*n;
    Basis B(n,M);
    for(int k=0;k<nrel;k++){
        int d=rel[3*k], b=rel[3*k+1], parity=rel[3*k+2];
        for(int x=0;x<n;x++){
            int y=x^d,z=x^b,w=x^d^b;
            if(x>y || x>z || x>w)continue;
            V v(n+1);
            v[x]=(v[x]+1)&(M-1); v[w]=(v[w]+1)&(M-1);
            v[y]=(v[y]-1)&(M-1); v[z]=(v[z]-1)&(M-1);
            v[n]=parity*M/2;
            if(!B.insert(std::move(v))){
                info[0]=k; info[1]=B.rank; info[2]=B.maxv;
                return 0;
            }

        }
    }
    info[0]=nrel;info[1]=B.rank;info[2]=B.maxv;
    return 1;
}

extern "C" __declspec(dllexport)
int torus_setup(int dim,int nrel,const int* rel) {
    delete working; int n=1<<dim,M=4*n;
    working=new Basis(n,M);
    for(int k=0;k<nrel;k++){
        int d=rel[3*k], b=rel[3*k+1], p=rel[3*k+2];
        for(int x=0;x<n;x++){
            int y=x^d,z=x^b,w=x^d^b;
            if(x>y || x>z || x>w)continue;
            V v(n+1);v[x]++;v[w]++;v[y]--;v[z]--;v[n]=p*M/2;
            if(!working->insert(std::move(v)))return 0;
        }
    }
    return 1;
}

extern "C" __declspec(dllexport)
int torus_local(int nr,const int* equations) {
    Basis B=*working;
    for(int j=0;j<nr;j++){
        V v(B.n+1);
        for(int k=0;k<=B.n;k++)v[k]=equations[j*(B.n+1)+k]&B.mask;
        if(!B.insert(std::move(v)))return 0;
    }
    return 1;
}

// Particular solution and generators of the homogeneous kernel.
extern "C" __declspec(dllexport)
int torus_param(int* out) {
    const Basis& B=*working;
    int rows=0;
    for(int h=-1;h<B.n;h++){
        if(h>=0 && !B.row[h].empty() && B.row[h][h]==1)continue;
        int* x=out+(rows++)*B.n;
        std::fill(x,x+B.n,0);
        if(h>=0)x[h]=B.row[h].empty()?1:(B.M/B.row[h][h]);
        for(int i=h<0?B.n-1:h-1;i>=0;i--){
            if(B.row[i].empty())continue;
            uint32_t rhs=h<0?B.row[i][B.n]:0;
            for(int j=i+1;j<B.n;j++)rhs-=B.row[i][j]*(uint32_t)x[j];
            rhs&=B.mask;
            if(rhs%B.row[i][i])return -1;
            x[i]=rhs/B.row[i][i];
        }
    }
    return rows;
}
