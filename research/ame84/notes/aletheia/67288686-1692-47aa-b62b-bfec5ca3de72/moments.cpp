#define IMPORT_FRAMES
#include "enumerate.cpp"
using W=uint64_t;
U top(U x){unsigned long i;_BitScanReverse(&i,x);return i;}
U lo(U x){unsigned long i;_BitScanForward(&i,x);return i;}
U high(W x){unsigned long i;_BitScanReverse64(&i,x);return i;}
struct Basis{
    W b[64]={};
    int n=0;
    void add(W x){
        while(x){
            U i=high(x);
            if(!b[i]) {b[i]=x;n++;break;}
            x^=b[i];
        }
    }
};
U cuts[70];
U columns(const Frame &w,U *cols,U *marked){
    U ker[5]={},piv=0;
    for(int i=0;i<8;i++) {
        cols[2*i]=sites[w[i]].a;cols[2*i+1]=sites[w[i]].b;
    }
    for(int i=0;i<16;i++) {
        U x=cols[i];
        while(x) {
            U j=top(x);
            if(!ker[j]) {ker[j]=x;piv|=1u<<i;break;}
            x^=ker[j];
        }
    }
    int j=0;
    for(int i=0;i<16;i++) marked[i]=piv&(1u<<i)?0:1u<<(j++);
    return j;
}
int duals(U mask,const U *cols,const U *marked,U *out){
    U ker[5]={},rep[5]={};int n=0;
    for(U bits=mask;bits;bits&=bits-1){
        U i=lo(bits),x=cols[i],y=marked[i];
        while(x){
            U j=top(x);
            if(!ker[j]) {ker[j]=x;rep[j]=y;break;}
            x^=ker[j];y^=rep[j];
        }
        if(!x) out[n++]=y;
    }
    return n;
}
W wedge(U x,U y) {
    W z=0;
    for(U bits=x|y;bits;bits&=bits-1){
        U i=top(bits&-bits);
        U row=((x>>i)&1 ? y:0)^((y>>i)&1 ? x:0);
        if(i) z|=W(row&((1u<<i)-1))<<(i*(i-1)/2);
    }
    return z;
}
int moment(const Frame &w){
    U cols[16],marked[16],vec[8];int d=columns(w,cols,marked);
    assert(d==11);
    Basis b;
    for(U s:cuts) {
        int n=duals(s,cols,marked,vec);
        assert(n==3||n==4);
        for(int i=0;i<n;i++) for(int j=0;j<i;j++) b.add(wedge(vec[i],vec[j]));
        if(b.n==55) break;
    }
    return 55-b.n;
}
vector<Frame> load(const char *path) {
    FILE *f=nullptr;fopen_s(&f,path,"rb");assert(f);
    fseek(f,0,SEEK_END);long z=ftell(f);rewind(f);
    assert(z%8==0);vector<Frame> frames(z/8);
    size_t n=fread(frames.data(),8,frames.size(),f);assert(n==frames.size());fclose(f);return frames;
}
void prepare() {
    init();int k=0;
    for(U i=0;i<256;i++) if(__popcnt(i)==4){
        U m=0;for(U j=0;j<8;j++) if((i>>j)&1)m|=3u<<(2*j);
        cuts[k++]=m;
    }
    assert(k==70);
    omp_set_num_threads(6);
}
#ifndef IMPORT_MOMENTS
int main(){
    prepare();
    auto frames=load("rank5.bin");
    vector<B> res(frames.size());
    int n=(int)frames.size();
    #pragma omp parallel for schedule(dynamic,512)
    for(int i=0;i<n;i++) res[i]=(B)moment(frames[i]);
    int hist[56]={};
    FILE *out=nullptr;fopen_s(&out,"exceptions.bin","wb");
    for(int i=0;i<n;i++){
        hist[res[i]]++;
        if(res[i])fwrite(frames[i].data(),8,1,out);
    }
    fclose(out);
    for(int i=0;i<56;i++)if(hist[i])printf("deficit %d : %d\n",i,hist[i]);
}
#endif
