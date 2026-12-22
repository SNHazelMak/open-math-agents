#define IMPORT_QUADRATIC
#include "quadratic.cpp"
U parity[65536],lin[16],spec[65536];
vector<U> options[65536];
int trials,exhausted,skipped,visits;
struct Constraint {
    U forbid=0,q=0;
    vector<U> vals;
    bool permits(U f) const {return !(spec[f]&forbid) && parity[f]==q;}
};
struct Graph {
    Constraint c[128];
    U v[128]={},ord[128]={};
    int budget=20000;
    bool solve(int d){
        if(d==7||--budget<=0)return true;
        visits++;
        int h=1<<d;
        auto &a=c[ord[h]];
        for(U x:a.vals){
            int k=1;v[h]=x;
            for(;k<h;k++){
                v[h+k]=v[k]^x;
                if(!c[ord[h+k]].permits(v[h+k]))break;
            }
            if(k==h && solve(d+1))return true;
        }
        return false;
    }
    bool run(){
        bool seen[128]={true};
        for(int i=1;i<128;i++) {
            auto &a=c[i];
            for(U f:options[a.q])if(a.permits(f))a.vals.push_back(f);
            if(a.vals.empty())return false;
        }
        for(int h=1;h<128;h*=2){
            // This score only chooses the next independent vector; never prune on it.
            double best=1e300;U z=0;
            for(U x=1;x<128;x++)if(!seen[x]){
                double score=1.0;
                for(int j=0;j<h;j++)score*=c[x^ord[j]].vals.size()/1000.0;
                if(score<best){best=score;z=x;}
            }
            assert(z);
            for(int j=1;j<h;j++)if(c[z^ord[j]].vals.size()<c[z].vals.size())z^=ord[j];
            for(int j=0;j<h;j++){ord[h+j]=z^ord[j];seen[ord[h+j]]=true;}
        }
        return solve(0);
    }
};
void tables(){
    for(U x=0;x<16;x++)for(U i=0;i<16;i++)lin[x]|=(__popcnt(i&x)%2)<<i;
    for(U f=0;f<65536;f+=2)if(!(__popcnt(f)%2)){
        for(U i=0;i<16;i++){
            U wt=__popcnt(f^lin[i]);
            if(wt!=8)spec[f]|=1u<<i;
            if(wt%4==2)parity[f]|=1u<<i;
        }
        options[parity[f]].push_back(f);
    }
}
bool graph(U *cols,U *marks,U *wt,W *qs,W q){
    trials++;
    for(U s:cuts){
        U vec[11]={};int n=duals(s,cols,marks,vec);if(n!=4)continue;
        Basis b;for(int i=0;i<4;i++)b.add(vec[i]);
        for(U i=0;i<11;i++)if(!b.b[i])vec[n++]=1<<i;
        assert(n==11);
        U all[2048]={};
        for(U i=1;i<2048;i++)all[i]=all[i&(i-1)]^vec[lo(i)];
        Graph g;
        for(int i=16;i<2048;i++){
            U x=all[i];auto &a=g.c[i/16];
            if(wt[x]<=4)a.forbid|=1u<<(i%16);
            if(__popcnt64(q&qs[x])%2)a.q|=1u<<(i%16);
        }
        if(!g.run()){exhausted++;return false;}
        if(g.budget>0)return true;
        skipped++;
    }
    return true;
}
int main(){
    prepare();tables();
    auto f=load("more.bin");
    for(int i=0;i<(int)f.size();i++){
        int r=test(f[i]);printf("frame %d maxrank %d\n",i,r);fflush(stdout);
    }
    printf("trials=%d exhausted=%d skipped_charts=%d visits=%d\n",trials,exhausted,skipped,visits);
}
