# Comprehensive small-order checks; run in g14. Only the 2-primary
# automorphism orders use the pre-existing exhaustive census.
SizeScreen([220,100]);;
P3Census:=function(n)
  local l,lo,f,k,x;
  l:=[];
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f:=InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for k in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      x:=SplitString(ReadLine(f)," \n");
      if Int(x[1])<>n or Int(x[2])<>k or not x[3] in ["cyc","ok","big"] then Error("census"); fi;
      if x[3]="cyc" then Add(l,0); else Add(l,Int(x[4])); fi;
    od;
    CloseStream(f);
  od;
  return l;
end;;
P3Run:=function(p,bound)
  local k,n,l,i,g,a,s,z,b,u,w,t,f,h,e,q,st,v,d,cen,ab,r,m,j,t1;
  Print("prime ",p," bound ",p^bound,"\n");
  for k in [1..bound] do
    n:=p^k;
    if p=2 then l:=P3Census(n); fi;
    st:=List([1..10],i->0);
    for i in [1..NrSmallGroups(n)] do
      g:=SmallGroup(n,i);
      st[1]:=st[1]+1;
      if p=2 and (l[i]=0)<>IsCyclic(g) then Error("wrong cyclic skip"); fi;
      if IsCyclic(g) then continue; fi;
      a:=fail;
      if p=2 then s:=l[i]; else a:=AutomorphismGroup(g); s:=Size(a); fi;
      if s<>p^LogInt(s,p) then continue; fi;
      st[2]:=st[2]+1;
      if s<n then Error("order drop"); fi;
      z:=Centre(g); e:=Exponent(z); ab:=AbelianInvariants(g); d:=Length(ab);
      if e>p then st[3]:=st[3]+1; fi;
      if not IsAbelian(g) then
        b:=Reversed(UpperCentralSeries(g))[3]; v:=Index(g,b);
        w:=AbelianInvariants(g/z);
        t:=Product(w,x->Product(AbelianInvariants(z),y->Gcd(x,y)));
        if s mod (t*v)<>0 then Error("X times inner"); fi;
        if IsCyclic(z) and Index(g,Centralizer(g,b))<>Index(b,z) then Error("cyclic pairing"); fi;
        if e>p and e<=Maximum(ab) and IsCyclic(z) then
          st[4]:=st[4]+1;
          if s mod (Product(ab,x->Gcd(e,x))*v)<>0 then Error("full central bound"); fi;
        fi;
        if s=t*v then st[5]:=st[5]+1; fi;
      fi;
      if s=n then st[6]:=st[6]+1; fi;
      if p=3 or n<=64 or s<=2^9 then
        if a=fail then a:=AutomorphismGroup(g); fi;
        if Size(a)<>s then Error("wrong census order"); fi;
        q:=Image(IsomorphismPcGroup(a)); cen:=Centre(q);
        h:=Exponent(cen); f:=Intersection(z,FrattiniSubgroup(g));
        st[7]:=st[7]+1;
        if h>Minimum(Exponent(f),Maximum(ab)) then Error("centre-exponent inequality"); fi;
        if h=e and e>p then st[8]:=st[8]+1; fi;
        if h<e then st[9]:=st[9]+1; fi;
        if s=n then
          Print("eq ",[n,i]," Z=",AbelianInvariants(z)," ZA=",AbelianInvariants(cen)," class=",NilpotencyClassOfGroup(g)," -> ",NilpotencyClassOfGroup(q),"\n");
          if e=h and e>p then st[10]:=st[10]+1; fi;
        fi;
      fi;
    od;
    Print("n=",n," stats=",st," cpu ms=",Runtime(),"\n");
  od;
end;;
Print("GAP ",GAPInfo.Version,"\n");
P3Run(3,6);
P3Run(2,8);
Print("DONE\n");
QUIT;
