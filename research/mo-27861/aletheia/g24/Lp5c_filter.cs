using System;
using System.IO;
using System.IO.Compression;
using System.Numerics;
using System.Text.RegularExpressions;
using System.Linq;
using System.Collections.Generic;

// Read just the first 420514 standard presentation records, using the
// packing convention of small7/smlgp7.g, SMALL_GROUP_FUNCS[18].
public class Lp5c {
    const string Alphabet = "%&()*+,-./0123456789:<=>ABCDEFGHIJKLMNOPQRSTUVWXYZ[]^abcdefghijklmnopqrstuvwxyz{}";
    static string[] Blocks(string path) {
        using var file = new GZipStream(File.OpenRead(path),CompressionMode.Decompress);
        using var reader = new StreamReader(file);
        var text = reader.ReadToEnd().Replace("\\\n","");
        const string piece = "\"[^\"]*\"";
        return Regex.Matches(text,@"Concatenation\(\s*"+piece+@"(?:,\s*"+piece+@")*\s*\)|"+piece)
          .Select(m=>string.Concat(Regex.Matches(m.Value,piece).Select(s=>s.Value.Trim('"')))).ToArray();
    }
    static int[] Trit(string s) {
        int[] outp=new int[4*s.Length];
        for (int i=0;i<s.Length;i++) {
            int a=Alphabet.IndexOf(s[i]);
            if(a<0) throw new Exception(s);
            for(int j=3;j>=0;j--,a/=3) outp[4*i+j]=a%3;
        }
        return outp;
    }
    static int[] Holes(int[] bits) => Enumerable.Range(0,120).Where(i=>bits[i]==2).ToArray();
    static IEnumerable<int[]> Decode(string s,string[] dict) {
        int[] bits=Trit(s.Substring(0,30)), free=Holes(bits);
        int len=(free.Length+3)/4, pos=30;
        while(pos<s.Length) {
            char marker=s[pos++];
            var head=Trit(s.Substring(pos,len)); pos+=len;
            for(int i=0;i<free.Length;i++) bits[free[i]]=head[i];
            var holes=Holes(bits);
            if(holes.Length>6) throw new Exception("body length");
            string body;
            if(marker=='!') {
                body=dict[81*Alphabet.IndexOf(s[pos])+Alphabet.IndexOf(s[pos+1])-1]; pos+=2;
            } else {
                if(marker!=' ') throw new Exception("marker");
                int start=pos;
                while(pos<s.Length && s[pos]!='!' && s[pos]!=' ') pos++;
                body=s.Substring(start,pos-start);
            }
            foreach(char ch in body) {
                int v=Alphabet.IndexOf(ch);
                if(v<0 || v>63) throw new Exception("body");
                for(int j=0;j<holes.Length;j++) bits[holes[j]]=(v>>(5-j))&1;
                yield return bits;
            }
        }
    }
    int[][] R=Enumerable.Range(0,9).Select(i=>new int[512>>i]).ToArray();
    int[] rhs=new int[81],conj=new int[512],K=new int[128],coord=new int[512];
    int[] act=new int[28],pivot=new int[28],basis=new int[7];
    int[] phi=new int[128];
    int[] pows=new int[512];
    static int Low(int x)=>BitOperations.TrailingZeroCount((uint)x);
    int Mul(int x,int y) {
        while(y!=0) {
            int j=Low(y); y&=y-1;
            x=(x&((1<<j)-1))|R[j][x>>j];
        }
        return x;
    }
    // x*g_i has prefix x_{<i}, an optional g_i or g_i^2, then the conjugate tail.
    void Tables(int[] bits,int d) {
        Array.Clear(rhs,0,81); int t=0;
        for(int i=1;i<9;i++)
          for(int k=0;k<i;k++) for(int j=k;j<i;j++)
            rhs[9*j+k]|=bits[t++]<<i;
        for(int j=0;j<81;j++) if((rhs[j]&((1<<d)-1))!=0) throw new Exception("Frattini");
        for(int i=8;i>=0;i--) {
            var row=R[i]; int square=rhs[10*i];
            for(int u=0;u<row.Length;u+=2) {
                if(u!=0) {
                    int y=u<<i,j=BitOperations.Log2((uint)y);
                    conj[u]=Mul(conj[u^(1<<(j-i))],(1<<j)|rhs[9*j+i]);
                }
                row[u]=(1<<i)|conj[u];
                row[u+1]=Mul(square,conj[u]);
            }
        }
    }
    bool Commutes(int x,int lo,int hi) {
        for(int i=lo;i<hi;i++) if(Mul(x,1<<i)!=Mul(1<<i,x)) return false;
        return true;
    }
    // Only called on the Frattini subgroup; S is its central p-torsion fixed by G.
    bool Shift(int x,int d,int rsize) {
        for(int i=0;i<d;i++) {
            int a=Mul(x,1<<i),b=Mul(1<<i,x);
            if(a==b) continue;
            bool match=false;
            for(int j=0;j<rsize;j++) if(Mul(b,pows[j])==a) {match=true;break;}
            if(!match) return false;
        }
        return true;
    }
    // Linear equations on values of a crossed homomorphism at a basis of G/Phi.
    int Der(int d,int k) {
        Array.Clear(act,0,d*k);
        for(int i=0;i<d;i++) for(int j=0;j<k;j++) {
            int b=basis[j];
            int diff=Mul(b,Mul(b,1<<i)^(1<<i));
            int v=coord[diff];
            if(v<0) throw new Exception("action");
            while(v!=0) { act[i*k+Low(v)]|=1<<j; v&=v-1; }
        }
        Array.Clear(pivot,0,d*k); int dim=d*k;
        for(int i=0;i<d;i++) for(int j=0;j<=i;j++) for(int m=0;m<k;m++) {
            int eq=act[i*k+m]<<(j*k);
            if(j!=i) eq^=act[j*k+m]<<(i*k);
            while(eq!=0) {
                int h=Low(eq);
                if(pivot[h]==0) { pivot[h]=eq; dim--; break; }
                eq^=pivot[h];
            }
        }
        return dim;
    }
    int Test(int[] bits,int d) {
        Tables(bits,d);
        int f=1<<d,rs=0,count=0,k=0;
        Array.Fill(coord,-1); coord[0]=0; K[0]=0;
        for(int x=0;x<512;x+=f) {
            if(Mul(x,x)!=0) continue;
            phi[count++]=x;
            if(!Commutes(x,d,9)) continue;
            if(Commutes(x,0,d)) pows[rs++]=x;
            if(coord[x]<0) {
                basis[k]=x;
                for(int i=0;i<(1<<k);i++) {
                    int y=Mul(K[i],x);
                    coord[y]=i+(1<<k); K[i+(1<<k)]=y;
                }
                k++;
            }
        }
        int r=Low(rs);
        if(rs!=(1<<r) || r<1) throw new Exception("socle");
        if(d*r>BitOperations.Log2((uint)count)+1) return 1;
        int b0=0;
        for(int i=0;i<(1<<k);i++) if(Shift(K[i],d,rs)) b0++;
        if(b0!=(1<<Low(b0))) throw new Exception("inner shifts");
        int deficit=d*r-Low(b0);
        if(deficit>1) return 2;
        int c=Der(d,k);
        if(c>BitOperations.Log2((uint)count)+1 || (deficit>0 && c>k+1)) return 3;
        int vmax=BitOperations.Log2((uint)count);
        bool outshift=false;
        for(int x=1;x<512;x++) {
            if((x&(f-1))==0 || Mul(x,x)!=0) continue;
            if(Commutes(x,0,9)) return 4;
            int sz=0;
            for(int j=0;j<count;j++) if(Mul(x,phi[j])==Mul(phi[j],x)) sz++;
            if(1+BitOperations.Log2((uint)sz)<c) continue;
            vmax=Math.Max(vmax,1+BitOperations.Log2((uint)sz));
            if(Commutes(x,d,9) && Shift(x,d,rs)) outshift=true;
        }
        if(vmax<c || (deficit>0 && !outshift)) return 5;
        return 0;
    }
    public void Run(string path,string dest) {
        var dict=Blocks(Path.Combine(path,"sml512.db.gz"));
        var stats=new int[6]; int id=0;
        using var output=new StreamWriter(Path.Combine(dest,"Lp5c_ids.g"));
        using var report=new StreamWriter(Path.Combine(dest,"Lp5c_filter.out"));
        using var sample=new StreamWriter(Path.Combine(dest,"Lp5c_sample.g"));
        output.WriteLine("ids5:=[");
        sample.WriteLine("sample5:=[");
        foreach(char ch in "abcde") foreach(var s in Blocks(Path.Combine(path,"sml512."+ch+".gz"))) {
            int number=0;
            foreach(var bits in Decode(s,dict)) {
                id++; number++;
                if(id==1 || (id>=60904 && id<=67612)) continue;
                int d=id<=2044?2:id<=60903?3:4;
                int rc=Test(bits,d); stats[rc]++;
                if(rc==0) output.WriteLine(id+",");
                if(id%(d==2?61:d==3?751:10007)==1 || stats[rc]<=3) {
                    BigInteger code=0;
                    foreach(int bit in bits) code=2*code+bit;
                    sample.WriteLine("["+id+","+code+","+rc+"],");
                }
                if(id%10000==0 || id==2044 || id==60903 || id==420514) {
                    report.WriteLine(id+" "+string.Join(" ",stats));output.Flush();
                }
                if(id==420514) { output.WriteLine("];;"); sample.WriteLine("];;"); return; }
            }
            if(number!=1000) throw new Exception("block count "+number+" at "+id);
        }
    }
}
