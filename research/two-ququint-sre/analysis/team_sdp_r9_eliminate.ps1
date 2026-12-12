param([int]$Prime = 1009, [int]$Budget = 360, [int]$Strategy = 0,
      [string]$Prefix = "analysis\team_sdp_r9", [string]$ProfilePath = "", [int]$Digits = 0)
$ErrorActionPreference = "Stop"
Add-Type -Language CSharp -TypeDefinition @'
using System;
using System.IO;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;

public static class SparsePivotR9 {
    static int Inv(int x, int p) {
        int y = 1, e = p-2;
        while(e > 0) {
            if ((e&1) != 0) y = y*x%p;
            x = x*x%p;
            e >>= 1;
        }
        if (y == 0) throw new Exception("zero pivot");
        return y;
    }
    static int[] BackSub(int p, int rank, int[] pivCol, int[][] pj, int[][] pv, int[] x) {
        for(int k=rank-1;k>=0;--k) {
            long sum=0; int[] js=pj[k], vs=pv[k];
            for(int h=0;h<js.Length;++h) sum+=x[js[h]]*vs[h];
            x[pivCol[k]]=(int)((p-sum%p)%p);
        }
        return x;
    }
    static List<int> Screen(int n, int m, int p, int first, int[] ptr, int[] ids, int[] val,
                            int rank, int[] pivCol, int[][] pj, int[][] pv, Random rng) {
        int[] x=new int[n];
        for(int i=0;i<n;++i) x[i]=rng.Next(p);
        BackSub(p,rank,pivCol,pj,pv,x);
        var result=new List<int>();
        for(int r=first;r<m;++r) {
            long v=0;
            for(int h=ptr[r];h<ptr[r+1];++h) v+=val[h]*x[ids[h]];
            if(v%p!=0) result.Add(r);
        }
        return result;
    }
    static void Lift(string prefix, int p, int n, int digits, int rank, int[] ptr, int[] ids,
                     int[] original, int[] fixedRows, int[] idToPivot, int[] pivCol,
                     int[][] pj, int[][] pv, int[][] lj, int[][] lv, int[] inv,
                     Stopwatch watch, int budget, int strategy) {
        if(strategy==5) {
            using(var stream=File.CreateText(prefix+"_basis_"+p+".txt")) {
                int checkedCount=0;
                for(int j=0;j<n;++j) {
                    if(idToPivot[j]>=0) continue;
                    var unit=new BigInteger[n];unit[j]=1;
                    var values=LiftVector(p,n,digits,rank,ptr,ids,original,fixedRows,pivCol,
                                          pj,pv,lj,lv,inv,watch,budget,unit,false);
                    stream.WriteLine(j);
                    stream.WriteLine(String.Join(" ",values));
                    ++checkedCount;
                    if(checkedCount%4==0)
                        Console.WriteLine("p={0} p-adic kernel digits={1} vectors={2} wall={3:F2}s",
                                          p,digits,checkedCount,watch.Elapsed.TotalSeconds);
                }
            }
            return;
        }
        string[] text=File.ReadAllLines(prefix+"_free.txt");
        if(text.Length!=n) throw new Exception("wrong coordinate count");
        var x=new BigInteger[n];
        for(int j=0;j<n;++j) if(idToPivot[j]<0) x[j]=BigInteger.Parse(text[j]);
        var proposed=LiftVector(p,n,digits,rank,ptr,ids,original,fixedRows,pivCol,
                                pj,pv,lj,lv,inv,watch,budget,x,true);
        using(var f=File.CreateText(prefix+"_adic_"+p+".txt")) {
            f.WriteLine(BigInteger.Pow(p,digits));
            foreach(BigInteger v in proposed) f.WriteLine(v);
        }
    }
    static BigInteger[] LiftVector(int p, int n, int digits, int rank, int[] ptr, int[] ids,
                                   int[] original, int[] fixedRows, int[] pivCol,
                                   int[][] pj, int[][] pv, int[][] lj, int[][] lv, int[] inv,
                                   Stopwatch watch, int budget, BigInteger[] x, bool verbose) {
        var r=new BigInteger[rank];
        for(int k=0;k<rank;++k) {
            int row=fixedRows[k];
            for(int h=ptr[row];h<ptr[row+1];++h) r[k]-=original[h]*x[ids[h]];
        }
        int[] y=new int[rank], d=new int[n];
        BigInteger modulus=1;
        for(int digit=0;digit<digits;++digit) {
            if(watch.Elapsed.TotalSeconds>budget) throw new Exception("p-adic budget");
            for(int k=0;k<rank;++k) {
                int[] js=lj[k], vs=lv[k];
                long b=(long)(r[k]%p);
                for(int h=0;h<js.Length;++h) b-=vs[h]*y[js[h]];
                int t=(int)(b%p);
                y[k]=(t<0?t+p:t)*inv[k]%p;
            }
            for(int k=rank-1;k>=0;--k) {
                int[] js=pj[k], vs=pv[k];
                long b=y[k];
                for(int h=0;h<js.Length;++h) b-=vs[h]*d[js[h]];
                int t=(int)(b%p);
                int j=pivCol[k];
                d[j]=t<0?t+p:t;
                x[j]+=modulus*d[j];
            }
            for(int k=0;k<rank;++k) {
                int row=fixedRows[k];long b=0;
                for(int h=ptr[row];h<ptr[row+1];++h) b+=(long)original[h]*d[ids[h]];
                BigInteger rem;
                r[k]=BigInteger.DivRem(r[k]-b,p,out rem);
                if(!rem.IsZero) throw new Exception("incorrect p-adic residual");
            }
            modulus*=p;
            if(verbose && ((digit+1)%16==0 || digit+1==digits))
                Console.WriteLine("p={0} p-adic digits={1}/{2} wall={3:F2}s",p,digit+1,digits,
                                  watch.Elapsed.TotalSeconds);
        }
        for(int j=0;j<n;++j) x[j]=(x[j]%modulus+modulus)%modulus;
        return x;
    }
    public static void Run(string prefix, int p, int budget, int strategy, string profile, int digits) {
        if (p >= 32000 || p < 3) throw new Exception("prime range");
        for (int d=2; d*d<=p; ++d) if (p%d==0) throw new Exception("not prime");
        var watch=Stopwatch.StartNew();
        int m,n,nnz;
        int[] labels, ptr, ids, val, original=null;
        using (var f=new BinaryReader(File.OpenRead(prefix+"_rows.bin"))) {
            m=f.ReadInt32(); n=f.ReadInt32(); nnz=f.ReadInt32();
            labels=new int[n]; ptr=new int[m+1]; ids=new int[nnz]; val=new int[nnz];
            if(digits>0) original=new int[nnz];
            for (int i=0;i<n;++i) labels[i]=f.ReadInt32();
            for (int i=0;i<=m;++i) ptr[i]=f.ReadInt32();
            for (int i=0;i<nnz;++i) {
                ids[i]=f.ReadInt32(); int c=f.ReadInt32();
                if(original!=null) original[i]=c;
                val[i]=c%p;
                if (val[i]<0) val[i]+=p;
            }
        }
        int zero=Array.IndexOf(labels,0);
        int[] fixedRows=null, fixedCols=null;
        if(profile.Length!=0) {
            using(var f=new BinaryReader(File.OpenRead(profile))) {
                f.ReadInt32(); int count=f.ReadInt32();
                fixedRows=new int[count]; fixedCols=new int[count];
                for(int k=0;k<count;++k) {fixedRows[k]=f.ReadInt32();fixedCols[k]=f.ReadInt32();}
            }
        }
        int[] freq=new int[n], idToPivot=new int[n];
        long[] a=new long[n];
        for(int i=0;i<n;++i) idToPivot[i]=-1;
        foreach(int j in ids) ++freq[j];
        int[][] pj=new int[n][], pv=new int[n][];
        int[][] lj=digits>0?new int[n][]:null, lv=digits>0?new int[n][]:null;
        int[] leftJ=digits>0?new int[n]:null, leftV=digits>0?new int[n]:null,
              diagonal=digits>0?new int[n]:null;
        int[] pivCol=new int[n], pivRow=new int[n];
        int rank=0, width=0, end=0;
        long fill=0, work=0;
        const int firstScreen=12000;
        List<int> scanned=null;
        int cursor=0, phaseRank=0, empty=0;
        var rng=new Random(p);
        for(int step=0;step<(fixedRows==null ? m : fixedRows.Length);++step) {
            int r=fixedRows==null ? step : fixedRows[step];
            if ((step&63)==0 && watch.Elapsed.TotalSeconds>budget) break;
            if(strategy==3 && fixedRows==null && step>=firstScreen) {
                if(scanned==null || cursor==scanned.Count || cursor>=320 || rank>=phaseRank+96) {
                    do {
                        scanned=Screen(n,m,p,firstScreen,ptr,ids,val,rank,pivCol,pj,pv,rng);
                        Console.WriteLine("p={0} rank={1} trial violations={2} wall={3:F2}s",
                                          p,rank,scanned.Count,watch.Elapsed.TotalSeconds);
                        empty=scanned.Count==0 ? empty+1 : 0;
                    } while (empty>0 && empty<3);
                    if(empty==3) break;
                    cursor=0;phaseRank=rank;
                }
                r=scanned[cursor++];
            }
            Array.Clear(a,0,n);
            for(int h=ptr[r];h<ptr[r+1];++h) {
                a[ids[h]]=val[h];
            }
            int leftCount=0;
            for(int k=0;k<rank;++k) {
                int col=pivCol[k];
                long x=a[col]; if(x==0) continue;
                a[col]=0;
                int c=(int)(x%p); if(c==0) continue;
                if(c<0)c+=p;
                if(lj!=null) {leftJ[leftCount]=k;leftV[leftCount++]=c;}
                int[] js=pj[k], vs=pv[k];
                work+=js.Length;
                for(int h=0;h<js.Length;++h) a[js[h]]-=c*vs[h];
            }
            int pivot=-1, count=0, score=int.MaxValue;
            for(int j=0;j<n;++j) {
                long x=a[j]; if(x==0) continue;
                int c=(int)(x%p);
                a[j]=c<0?c+p:c;
                if(c==0)continue;
                ++count;
                if(j==zero) continue;
                int s=strategy==1 ? j : strategy==2 ? -j : freq[j];
                if(s<score || (s==score && j<pivot)) {score=s;pivot=j;}
            }
            if(pivot<0 && count>0) {
                if (count!=1 || a[zero]==0) throw new Exception("lost pivot");
                pivot=zero;
            }
            if(fixedRows!=null) {
                pivot=fixedCols[step];
                if(a[pivot]==0) throw new Exception("zero fixed pivot at step "+step);
            }
            if(pivot>=0) {
                int[] js=new int[count-1], vs=new int[count-1];
                int inv=Inv((int)a[pivot],p), k=0;
                for(int j=0;j<n;++j) {
                    if(a[j]!=0 && j!=pivot) {js[k]=j;vs[k++]=(int)a[j]*inv%p;}
                }
                pj[rank]=js; pv[rank]=vs; pivRow[rank]=r; pivCol[rank]=pivot;
                if(lj!=null) {
                    diagonal[rank]=inv;
                    lj[rank]=new int[leftCount];lv[rank]=new int[leftCount];
                    Array.Copy(leftJ,lj[rank],leftCount);Array.Copy(leftV,lv[rank],leftCount);
                }
                idToPivot[pivot]=rank++; fill+=count; width=Math.Max(width,count);
            }
            end=step+1;
            if(fixedRows==null && ((end%10000)==0 || end==m))
                Console.WriteLine("p={0} rows={1} rank={2} fill={3} width={4} updates={5} wall={6:F2}s",
                                  p,end,rank,fill,width,work,watch.Elapsed.TotalSeconds);
        }
        Console.WriteLine("p={0} processed={1}/{2} modular_independent={3} zero_pivot={4} fill={5} width={6} updates={7} wall={8:F2}s",
                          p,end,fixedRows==null?m:fixedRows.Length,rank,idToPivot[zero],fill,width,work,watch.Elapsed.TotalSeconds);
        if(fixedRows!=null) {
            if(end!=fixedRows.Length) throw new Exception("fixed-profile elimination budget");
            if(strategy==4) {
                int checkedCount=0;
                for(int j=0;j<n;++j) {
                    if(idToPivot[j]>=0) continue;
                    if(watch.Elapsed.TotalSeconds>budget) throw new Exception("modular replay budget");
                    int[] vec=new int[n];
                    vec[j]=1;
                    BackSub(p,rank,pivCol,pj,pv,vec);
                    for(int row=0;row<m;++row) {
                        long b=0;
                        for(int h=ptr[row];h<ptr[row+1];++h) b+=val[h]*vec[ids[h]];
                        if(b%p!=0) throw new Exception("modular kernel fails original row "+row);
                    }
                    ++checkedCount;
                }
                Console.WriteLine("p={0} rank exactly {1}; {2} independent kernel vectors passed all {3} rows; wall={4:F2}s",
                                  p,rank,checkedCount,m,watch.Elapsed.TotalSeconds);
                return;
            }
            if(digits>0) {
                Lift(prefix,p,n,digits,rank,ptr,ids,original,fixedRows,idToPivot,pivCol,
                     pj,pv,lj,lv,diagonal,watch,budget,strategy);
                return;
            }
            throw new Exception("fixed profile requires rank check or p-adic lift");
        }
        using(var f=new BinaryWriter(File.Create(prefix+"_p"+p+"_s"+strategy+".bin"))) {
            f.Write(end); f.Write(rank);
            for(int k=0;k<rank;++k) {f.Write(pivRow[k]); f.Write(pivCol[k]);}
        }
    }
}
'@
[SparsePivotR9]::Run($Prefix, $Prime, $Budget, $Strategy, $ProfilePath, $Digits)
