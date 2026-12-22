#define IMPORT_MOMENTS
#include "moments.cpp"
W square(U x) {
    W z=0;
    for(U b=x;b;b&=b-1){
        U i=lo(b);
        if(i) z|=W(x&((1u<<i)-1))<<(i*(i-1)/2);
    }
    return z;
}
// Use only the polar constraints first. Lift q by solving for its linear coefficients.
struct Lin {
    U b[11]={};W a[11]={};int n=0;
    W add(U x){
        W z=square(x);
        while(x){
            U j=lo(x);
            if(!b[j]){b[j]=x;a[j]=z;n++;return 0;}
            x^=b[j];z^=a[j];
        }
        return z;
    }
};
int rankmom(W q){
    Basis a;
    for(int i=0;i<11;i++){
        U row=0;
        for(int j=0;j<11;j++) if(wedge(1<<i,1<<j)&q)row|=1u<<j;
        a.add(row);
    }
    return a.n;
}
#ifdef IMPORT_QUADRATIC
bool graph(U*,U*,U*,W*,W);
#endif
int test(const Frame&w){
    U cols[16],marks[16],v[8];columns(w,cols,marks);
    Basis b;Lin l;
    for(U s:cuts){
        int n=duals(s,cols,marks,v);
        for(int i=0;i<n;i++){
            if(l.n!=11)l.add(v[i]);
            for(int j=0;j<i;j++)b.add(wedge(v[i],v[j]));
        }
    }
    if(l.n!=11)return 99;
    W qv[16]={};
    int t=0;
    for(int i=0;i<55;i++) if(!b.b[i]){
        W x=W(1)<<i;
        for(int j=i+1;j<55;j++)if(__popcnt64(b.b[j]&x)%2)x|=W(1)<<j;
        assert(t<16);
        qv[t++]=x;
    }
    U site[2048]={};
    U ker[5]={},rep[5]={},words[2048]={};
    for(U i=0;i<16;i++){
        U x=cols[i],y=1u<<i;
        while(x){
            U j=top(x);
            if(!ker[j]){ker[j]=x;rep[j]=y;break;}
            x^=ker[j];y^=rep[j];
        }
        if(!x)words[marks[i]]=y;
    }
    W qs[2048];U wt[2048];
    for(U i=1;i<2048;i++){
        words[i]=words[i&-i]^words[i&(i-1)];
        U x=words[i];site[i]=(x|x>>1)&0x5555; wt[i]=__popcnt(site[i]);
        qs[i]=l.add(i);
    }
    int best=0;
    for(int m=1;m<1<<t;m++){
        W q=0;
        for(U e=m;e;e&=e-1)q^=qv[lo(e)];
        int h[0x5556]={};bool ok=true;
        for(int i=1;i<2048;i++)if(__popcnt64(q&qs[i])%2){
            if(wt[i]<=4 || (wt[i]==6&&++h[site[i]]>16)){ok=false;break;}
        }
#ifdef IMPORT_QUADRATIC
        if(ok)ok=graph(cols,marks,wt,qs,q);
#endif
        if(ok)best=max(best,rankmom(q));
    }
    return best;
}
#ifndef IMPORT_QUADRATIC
int main(){
    prepare();
    auto frames=load("hard.bin");
    vector<B> res(frames.size());
    int n=(int)frames.size();
    #pragma omp parallel for schedule(dynamic,16)
    for(int i=0;i<n;i++) res[i]=(B)test(frames[i]);
    int hist[100]={};
    FILE *out=nullptr;fopen_s(&out,"more.bin","wb");
    for(int i=0;i<n;i++){
        hist[res[i]]++;
        if(res[i])fwrite(frames[i].data(),8,1,out);
    }
    fclose(out);
    for(int i=0;i<100;i++)if(hist[i])printf("maxrank %d : %d\n",i,hist[i]);
}
#endif
