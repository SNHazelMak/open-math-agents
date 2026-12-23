using System;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text.RegularExpressions;
using System.Collections.Generic;

public class Lp5cClique {
    int[][] right;
    ulong[][] adj;
    int words;
    int Mul(int x,int y) {
        while(y!=0) {
            int i=BitOperations.TrailingZeroCount((uint)y);
            y&=y-1;
            x=(x&((1<<i)-1))|right[i][x>>i];
        }
        return x;
    }
    void Pc(int n,int[] data) {
        int N=1<<n;
        right=new int[n][];
        if(data.Length!=n*(n+1)/2 || n>23) throw new Exception("pc data");
        int[] tail=new int[N];
        for(int i=n-1;i>=0;i--) {
            var row=right[i]=new int[N>>i];
            int sq=data[i*(i+1)/2+i];
            for(int u=0;u<row.Length;u+=2) {
                if(u!=0) {
                    int j=BitOperations.Log2((uint)(u<<i));
                    int comm=data[j*(j+1)/2+i];
                    if((comm&((2<<i)-1))!=0) throw new Exception("invalid suffix");
                    tail[u]=Mul(tail[u^(1<<(j-i))],Mul(1<<j,comm));
                }
                row[u]=(1<<i)|tail[u];
                row[u+1]=Mul(sq,tail[u]);
            }
            if(row.Distinct().Count()!=row.Length) throw new Exception("not a permutation");
        }
    }
    // Greedily color a candidate set. The prefix of vertices through the
    // current color gives a clique upper bound during reverse branching.
    bool Clique(ulong[] pool,int need) {
        var left=(ulong[])pool.Clone();
        var avail=new ulong[words];
        var order=new List<int>(); var colors=new List<int>();
        int color=0;
        while(true) {
            Array.Copy(left,avail,words); bool more=false; color++;
            for(int w=0;w<words;w++) while(avail[w]!=0) {
                int k=BitOperations.TrailingZeroCount(avail[w]);
                int v=(w<<6)+k; more=true;
                order.Add(v); colors.Add(color);
                avail[w]&=~(1UL<<k); left[w]&=~(1UL<<k);
                for(int j=w;j<words;j++) avail[j]&=~adj[v][j];
            }
            if(!more) break;
        }
        for(int i=order.Count-1;i>=0 && colors[i]>=need;i--) {
            if(need==1) return true;
            int v=order[i]; pool[v>>6]&=~(1UL<<(v&63));
            int size=0;
            for(int j=0;j<words;j++) size+=BitOperations.PopCount(left[j]=pool[j]&adj[v][j]);
            if(size>=need-1 && Clique(left,need-1)) return true;
        }
        return false;
    }
    public void Run(string path,string output) {
        using var log=new StreamWriter(output); log.AutoFlush=true;
        using var input=new StreamReader(new FileStream(path,FileMode.Open,FileAccess.Read,FileShare.ReadWrite));
        foreach(string line in input.ReadToEnd().Split('\n').Where(l=>l.StartsWith("TABLE "))) {
            var data=Regex.Matches(line,@"\d+").Select(m=>int.Parse(m.Value)).ToArray();
            int n=data[2],N=1<<n;
            Pc(n,data.Skip(3).ToArray());
            var all=Enumerable.Range(0,N).Where(x=>Mul(x,x)==0).ToList();
            var S=all.Where(x=>Enumerable.Range(0,n).All(i=>Mul(x,1<<i)==Mul(1<<i,x))).ToList();
            var reps=all.Where(x=>x!=0 && S.All(z=>Mul(x,z)>=x)).ToList();
            int t=reps.Count;
            if((t+1)*S.Count!=all.Count) throw new Exception("cosets");
            log.WriteLine($"input={data[0]}.{data[1]} n={n} involutions={all.Count-1} |S|={S.Count} reps={t}");
            if(t>25000) throw new Exception("graph too large");
            words=(t+63)/64; adj=Enumerable.Range(0,t).Select(i=>new ulong[words]).ToArray();
            var pool=new ulong[words];
            for(int i=0;i<t;i++) {
                pool[i>>6]|=1UL<<(i&63);
                for(int j=0;j<i;j++) if(Mul(reps[i],reps[j])==Mul(reps[j],reps[i])) {
                    adj[i][j>>6]|=1UL<<(j&63); adj[j][i>>6]|=1UL<<(i&63);
                }
            }
            int d=0;
            while(Clique((ulong[])pool.Clone(),(2<<d)-1)) d++;
            log.WriteLine($"exact rank={d+BitOperations.Log2((uint)S.Count)} clique={(1<<d)-1}");
        }
    }
}
