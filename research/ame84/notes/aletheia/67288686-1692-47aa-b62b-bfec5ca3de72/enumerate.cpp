#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
#include <intrin.h>
#include <omp.h>
#include <cassert>
using namespace std;
using U = unsigned;
using B = unsigned char;
using Frame = array<B,8>;
struct Space { U a,b,c; };
vector<Space> sites;
B id[32][32], dim[32];
vector<int> extensions[6];
U zero[187], lines[155];

void init() {
    for(U i=1;i<32;i++) dim[i]=1+dim[i/2];
    for(U i=1;i<32;i++) for(U j=i+1;j<32;j++) if(j<(i^j)) {
        for(U a:{i,j,i^j}) for(U b:{i,j,i^j}) if(a!=b) id[a][b]=(B)sites.size();
        lines[sites.size()]=(1u<<i)|(1u<<j)|(1u<<(i^j));
        sites.push_back({i,j,i^j});
    }
    for(U i=1;i<32;i++) {id[i][0]=(B)sites.size();sites.push_back({i,0,0});}
    id[0][0]=(B)sites.size(); sites.push_back({0,0,0});
    for(int i=0;i<187;i++){
        auto [a,b,c]=sites[i];
        for(U j=1;j<32;j++) if(!(__popcnt(j&a)%2 || __popcnt(j&b)%2)) zero[i]|=1u<<j;
        for(U r=0;r<=5;r++) {
            U k=1u<<r;
            if((a<k && b<k) || (a==k && (b==2*k || !b)) || (a<k && b==k))
                extensions[r].push_back(i);
        }
    }
}

// f maps the currently spanned old subspace onto [0,k); outside it f is 255.
struct Map {
    B f[32],inv[32];
    U k;
    void push(U v) {
        for(U i=0;i<k;i++) {
            U w=inv[i]^v;
            f[w]=(B)(i+k);
            inv[i+k]=(B)w;
        }
        k*=2;
    }
};

bool smaller(const Frame &w,int n,int p,U avail,const Map &m) {
    if(p==n) return false;
    int tie[8],nt=0;
    U prev=255,k=m.k;
    for(U bits=avail;bits;bits&=bits-1){
        unsigned long j; _BitScanForward(&j,bits);
        if(w[j]==prev) continue;
        prev=w[j];
        auto [a,b,c]=sites[prev];
        U x=m.f[a],y=m.f[b],z=m.f[c],t;
        if(!b) t=id[min(x,k)][0];
        else if(x<k && y<k) t=id[x][y];
        else {
            U l=min(x,min(y,z));
            t=l<k?id[l][k]:id[k][2*k];
        }
        if(t<w[p]) return true;
        if(t==w[p]) tie[nt++]=j;
    }
    for(int i=0;i<nt;i++){
        int j=tie[i]; U rest=avail^(1u<<j);
        auto [a,b,c]=sites[w[j]];
        if(m.f[a]<k && m.f[b]<k) {
            if(smaller(w,n,p+1,rest,m)) return true;
        } else if(!b) {
            Map u=m;u.push(a);
            if(smaller(w,n,p+1,rest,u)) return true;
        } else {
            for(U x:{a,b,c}) if(m.f[x]==255){
                Map u=m;u.push(x);
                if(u.f[a]!=255 && u.f[b]!=255) {
                    if(smaller(w,n,p+1,rest,u)) return true;
                } else for(U y:{a,b,c}) if(x!=y) {
                    Map v=u;v.push(y);
                    if(smaller(w,n,p+1,rest,v)) return true;
                }
            }
        }
    }
    return false;
}

bool canonical(const Frame &w,int n) {
    Map m={};memset(m.f,255,sizeof m.f);m.k=1;m.f[0]=0;
    return !smaller(w,n,0,(1u<<n)-1,m);
}

bool valid(const Frame &w,int n,int d){
    if(n<=3) return true;
    U cap=d==5?~1u:(1u<<(1u<<d))-2;
    U a=0,b=0,c=0,e=0,h=0;
    for(int i=0;i<n;i++){
        U z=zero[w[i]]&cap;
        if(z&h) return false;
        h|=z&e; e|=z&c;c|=z&b;b|=z&a;a|=z;
    }
    // Any four sites span dimension at least d-1.
    if(__popcnt(e)>=3) {
        for(U i=0;i<(U)n;i++) for(U j=0;j<i;j++) for(U k=0;k<j;k++) for(U l=0;l<k;l++)
            if(__popcnt(e&zero[w[i]]&zero[w[j]]&zero[w[k]]&zero[w[l]])>1) return false;
    }
    return true;
}

struct Node {Frame w;int r;};
void extend(Node node,int n,int d,vector<Node>&ans){
    auto &w=node.w;
    for(int t:extensions[node.r]){
        if(n && t<w[n-1]) continue;
        U r=max((U)node.r,(U)dim[max(sites[t].a,sites[t].b)]);
        if(r>d || r+2*(7-n)<d) continue;
        w[n]=(B)t;
        if(valid(w,n+1,d)&&canonical(w,n+1)) ans.push_back({w,(int)r});
    }
}

#ifndef IMPORT_FRAMES
int main(int argc,char **argv){
    init();
    omp_set_num_threads(6);
    for(int d=0;d<=5;d++) {
        double t=omp_get_wtime();
        vector<Node> nodes(1);
        for(int n=0;n<8;n++){
            vector<Node> next[6];
            int size=(int)nodes.size();
            #pragma omp parallel for schedule(static)
            for(int i=0;i<size;i++) extend(nodes[i],n,d,next[omp_get_thread_num()]);
            nodes.clear();
            for(auto &v:next) nodes.insert(nodes.end(),v.begin(),v.end());
            printf("d=%d n=%d frames=%zu t=%.2f\n",d,n+1,nodes.size(),omp_get_wtime()-t);fflush(stdout);
        }
        char path[100];sprintf_s(path,"rank%d.bin",d);
        FILE *out=nullptr;fopen_s(&out,path,"wb");
        for(auto &x:nodes) fwrite(x.w.data(),1,8,out);
        fclose(out);
    }
}
#endif
