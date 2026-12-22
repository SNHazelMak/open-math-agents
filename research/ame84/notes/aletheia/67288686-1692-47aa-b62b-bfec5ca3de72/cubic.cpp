#define IMPORT_MOMENTS
#include "moments.cpp"
struct Row {
    W a[5]={};
    void add(int i){a[i/64]|=W(1)<<(i%64);}
    int first()const {
        for(int i=0;i<5;i++)if(a[i]){
            unsigned long j;_BitScanForward64(&j,a[i]);return i*64+j;
        }
        return 298;
    }
    void reduce(const Row &v){
        for(int i=0;i<5;i++)a[i]^=v.a[i];
    }
};
Row basisrow[4096];U sorted6[28],sorted5[56];
void formtables(){
    int n=0;
    for(int d=1;d<=3;d++)for(U u=1;u<4096;u++)if(__popcnt(u)==d){
        for(U v=0;v<4096;v++)if((u&v)==u)basisrow[v].add(n);
        n++;
    }
    assert(n==298);
    int i=0,j=0;
    for(U x=0;x<=0x5555;x++)if(!(x&0xaaaa)) {
        if(__popcnt(x)==6) sorted6[i++]=x;
        if(__popcnt(x)==5) sorted5[j++]=x;
    }
}
struct Solver{
    Row piv[298];
    U image[4096]={},count[0x5556]={};
    W freevars[298]={};
    void insert(Row x){
        while(1) {
            int i=x.first();
            if(i==298)return;
            if(piv[i].first()==298){piv[i]=x;return;}
            x.reduce(piv[i]);
        }
    }
    W eval(const Row &r){
        W a=0;
        for(int i=0;i<5;i++)for(W b=r.a[i];b;b&=b-1)a^=freevars[64*i+high(b&-b)];
        return a;
    }
    int test(const Frame &w){
        U cols[16],marks[16];int cols_rank=columns(w,cols,marks);assert(cols_rank==12);
        U ker[5]={},rep[5]={};
        for(U i=0;i<16;i++){
            U x=cols[i],y=1u<<i;
            while(x){
                U j=top(x);
                if(!ker[j]){ker[j]=x;rep[j]=y;break;}
                x^=ker[j];y^=rep[j];
            }
            if(!x)image[marks[i]]=y;
        }
        for(U i=1;i<4096;i++){
            U x=image[i&-i]^image[i&(i-1)];
            image[i]=x;
            if(__popcnt((x|x>>1)&0x5555)<=4)insert(basisrow[i]);
        }
        for(int i=0;i<78;i++)if(piv[i].first()==298)return 100;
        int r=0;
        for(int i=297;i>=0;i--) {
            if(piv[i].first()==298)freevars[i]=W(1)<<(r++);
            else freevars[i]=eval(piv[i]);
            if(r>20)return 101;
        }
        if(!r)return 0;
        vector<pair<U,W>> tests;
        for(U i=1;i<4096;i++){
            U x=image[i],s=(x|x>>1)&0x5555;
            W v=eval(basisrow[i]);
            assert(!v||__popcnt(s)>4);
            if(v) tests.push_back({s,v});
        }
        for(U x=1;x<(1u<<r);x++){
            bool ok=true;
            for(U s:sorted6)count[s]=0;
            for(U s:sorted5)count[s]=0;
            for(U i=0;i<8;i++)count[0x5555^(1u<<(2*i))]=0;
            count[0x5555]=0;
            for(auto [s,v]:tests)if(__popcnt64(x&v)%2){
                U k=__popcnt(s);
                if(++count[s]>(k<=6?16:k==7?48:304)){ok=false;break;}
            }
            if(ok)return 50+r;
        }
        return r;
    }
};
int main(){
    prepare();formtables();auto frames=load("long4.bin");
    vector<int> res(frames.size());int n=(int)frames.size();
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<n;i++)res[i]=Solver{}.test(frames[i]);
    int hist[102]={};FILE *f=nullptr;fopen_s(&f,"unresolved4.bin","wb");
    for(int i=0;i<n;i++){
        hist[res[i]]++;
        if(res[i]>=50)fwrite(frames[i].data(),8,1,f);
    }
    fclose(f);
    for(int i=0;i<102;i++)if(hist[i])printf("code %d : %d\n",i,hist[i]);
}
