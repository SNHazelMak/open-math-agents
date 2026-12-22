# P6 scan: cheap P4 filters (Steps 1, 2, 2b, F1) on the open ranges.
# Usage: set M, RANGE, then Read this file.
HomCount:=function(a,z) return Product(a,x->Product(z,y->Gcd(x,y))); end;;
Embeds:=function(h,g)
  h:=Reversed(SortedList(Filtered(h,x->x>1)));
  g:=Reversed(SortedList(Filtered(g,x->x>1)));
  if Length(h)>Length(g) then return false; fi;
  return ForAll([1..Length(h)],j->h[j]<=g[j]);
end;;
ZList:=function(nmax)
  local l,n,pa;
  l:=[];
  for n in [2..nmax] do
    for pa in Partitions(n) do
      if pa[1]>=2 then Add(l,List(pa,x->2^x)); fi;
    od;
  od;
  return l;
end;;
CheapScan:=function(m,range)
  local Zl,cnt,i,I,w,zi,u,v,z,n,e,uu,t0,hw,ok,surv,nab;
  Zl:=ZList(9-3);
  cnt:=0; nab:=0; surv:=[];
  for i in range do
    I:=SmallGroup(2^m,i);
    if IsAbelian(I) then continue; fi;
    nab:=nab+1;
    w:=Reversed(SortedList(AbelianInvariants(I)));
    zi:=AbelianInvariants(Centre(I));
    u:=LogInt(Product(zi),2); v:=m-u;
    ok:=[];
    for z in Zl do
      n:=LogInt(Product(z),2); e:=z[1];
      if m+n<9 then continue; fi;
      uu:=ShallowCopy(w); uu[1]:=Maximum(uu[1],e);
      t0:=LogInt(HomCount(uu,z),2);
      if v+t0>9 then continue; fi;
      hw:=Concatenation(List(w,x->List(z,y->Gcd(x,y))));
      if not Embeds(zi,hw) then continue; fi;
      if HomCount(w,z)>=Product(z)*Product(zi) then continue; fi;   # (A1)
      if Length(z)=1 and w[1]<4 then continue; fi;                   # (F1)
      Add(ok,z);
    od;
    if ok<>[] then
      cnt:=cnt+1;
      Add(surv,[i,Length(w),w,zi,ok]);
      Print("CHEAP ",[m,i,Length(w),w,zi,ok],"\n");
    fi;
  od;
  Print("SUMMARY m=",m," range ",range[1],"..",range[Length(range)]," nonabelian ",nab," cheap-survivors ",cnt,"\n");
  return surv;
end;;
