// Bounded exhaustive search over cosets at a translated root.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <intrin.h>

typedef uint64_t Bits;
enum { MAXN=512, MAXQ=65536, BLOCKS=1024, SIDES=70, LABELS=8*8*8*3 };
typedef struct {
    int q, side, next, label[12];
} Edge;
typedef struct {
    Bits live[BLOCKS];
    int choices[81], count, length;
} Level;
typedef struct {
    int size, blocks, length, ids[65536], heads[MAXQ], members[MAXN], where[MAXQ];
    int paired[MAXN][SIDES], edgecount;
    unsigned char multiplicity[MAXN][LABELS];
    Edge edge[70*81+1];
    Bits permuted[64][BLOCKS];
    int domain[SIDES][81], num[SIDES];
    Level stack[MAXN+1];
} Search;

static int included(const Bits *set, int x) {
    return (int)((set[x>>6]>>(x&63))&1);
}

static void setup(Search *s, const int *p, int n, const int *four,
                  const unsigned char *bad, int pivots) {
    s->size=512/n;
    s->blocks=1024/n;
    int a=0;
    for (int x=0;x<65536;x++) if (!(x&pivots)) {
        for (int j=0;j<n;j++) s->ids[x^p[j]]=a;
        if (!bad[x]) s->permuted[0][a>>6]|=(Bits)1<<(a&63);
        a++;
    }
    // A quotient XOR is a block permutation and a within-block permutation.
    for (int i=1;i<64;i++) {
        int bit=i&-i;
        Bits mask=UINT64_MAX/(((Bits)1<<bit)+1);
        for (int j=0;j<s->blocks;j++) {
            Bits b=s->permuted[i^bit][j];
            s->permuted[i][j]=((b&mask)<<bit)|((b>>bit)&mask);
        }
    }
    for (int i=0;i<70*81;i++) {
        int y=four[i], q=s->ids[y], side=i/81;
        if (bad[y]) continue;
        Edge *e=&s->edge[++s->edgecount];
        e->side=side;
        e->q=q;
        e->next=s->heads[q];
        s->heads[q]=s->edgecount;
        s->domain[side][s->num[side]++]=q;
        int k=0;
        for (int u=0;u<8;u++) if ((y>>(2*u))&3)
            for (int v=0;v<8;v++) if (u!=v && ((y>>(2*v))&3))
                for (int w=v+1;w<8;w++) if (u!=w && ((y>>(2*w))&3))
                    e->label[k++]=((u*8+v)*8+w)*3+((y>>(2*u))&3)-1;
    }
    memset(s->stack[0].live,255,sizeof(s->stack[0].live));
}

// Every insertion is fully journalled even if it proves inconsistent:
// paired stores the first incident edge, and later duplicates never replace it.
static int extend(Search *s, Bits *live, int first) {
    int queue[MAXN], end=1, pos=0;
    queue[0]=first;
    while (pos<end) {
        int x=queue[pos++];
        if (s->where[x]) continue;
        if (!included(live,x) || s->length==s->size) return 0;
        int h=s->length++, ok=1;
        s->members[h]=x;
        s->where[x]=h+1;
        for (int j=0;j<s->blocks;j++) live[j]&=s->permuted[x&63][j^(x>>6)];
        for (int j=0;j<=h;j++) {
            int d=x^s->members[j];
            for (int a=s->heads[d];a;a=s->edge[a].next) {
                Edge *e=&s->edge[a];
                for (int t=0;t<=(j!=h);t++) {
                    int r=t?h:j, *row=s->paired[r], m=e->side;
                    if (row[m]) { ok=0; continue; }
                    row[m]=a;
                    if (ok) {
                        int root=s->members[r];
                        for (int k=0;k<s->num[m];k++) {
                            int q=s->domain[m][k];
                            if (q==d) continue;
                            int z=root^q;
                            live[z>>6]&=~((Bits)1<<(z&63));
                        }
                    }
                    for (int l=0;l<12;l++)
                        if (++s->multiplicity[r][e->label[l]]>2) ok=0;
                    if (!ok || !row[69-m]) continue;
                    int z=s->members[r]^d^s->edge[row[69-m]].q;
                    if (s->where[z]) continue;
                    int k=pos;
                    while (k<end && queue[k]!=z) k++;
                    if (k==end) {
                        // All queued elements are distinct; processed entries are members.
                        if (end==s->size) ok=0;
                        else queue[end++]=z;
                    }
                }
            }
        }
        if (!ok) return 0;
    }
    return 1;
}

static void rewind_to(Search *s, int length) {
    while (s->length>length) {
        int h=--s->length, x=s->members[h];
        s->where[x]=0;
        for (int j=0;j<=h;j++) {
            int d=x^s->members[j];
            for (int a=s->heads[d];a;a=s->edge[a].next) {
                Edge *e=&s->edge[a];
                for (int t=0;t<=(j!=h);t++) {
                    int r=t?h:j;
                    if (s->paired[r][e->side]!=a) continue;
                    s->paired[r][e->side]=0;
                    for (int l=0;l<12;l++) --s->multiplicity[r][e->label[l]];
                }
            }
        }
    }
}

// A complementary side must be accompanied by its diagonal. Branch on the
// shortest surviving list; an unprocessed root can always be left undecided.
static int branch(Search *s, Level *level) {
    int best=82;
    level->count=0;
    level->length=s->length;
    for (int pass=0;pass<2 && best==82;pass++) for (int m=0;m<70;m++) {
        if (s->paired[0][m]) continue;
        int list[81], n=0, b=s->edge[s->paired[0][69-m]].q;
        if ((!b)!=pass) continue;
        for (int j=0;j<s->num[m] && n<best;j++) {
            int q=s->domain[m][j];
            if (included(level->live,q) && included(level->live,b^q)) list[n++]=q;
        }
        if (!n) return 0;
        if (n<best) {
            best=level->count=n;
            memcpy(level->choices,list,n*sizeof(int));
            if (n==1) break;
        }
    }
    return best==82 ? -1 : best;
}

__declspec(dllexport) int joint(const int *p, int n, const int *four, const unsigned char *bad,
                                int pivots, int budget, int *nodes) {
    if (n!=1 && n!=2 && n!=4 && n!=8 && n!=16) return -2;
    Search *s=calloc(1,sizeof(Search));
    if (!s) return -2;
    setup(s,p,n,four,bad,pivots);
    int depth=0, result=1;
    Level *stack=s->stack;
    stack[0].choices[0]=0;
    stack[0].count=1;
    while (depth>=0) {
        Level *parent=&stack[depth];
        rewind_to(s,parent->length);
        if (!parent->count) { depth--; continue; }
        if (*nodes>=budget) { result=0; break; }
        (*nodes)++;
        if (depth>=s->size) { depth--; continue; } // Missing side needs a fresh coset.
        Level *child=&stack[depth+1];
        memcpy(child->live,parent->live,s->blocks*sizeof(Bits));
        if (!extend(s,child->live,parent->choices[--parent->count])) continue;
        int count=branch(s,child);
        if (count<0) { result=-1; break; }
        if (count) depth++;
    }
    free(s);
    return result;
}
