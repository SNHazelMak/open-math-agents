# Run in g12. Reuse order data for n = 2^k only; recompute every internal edge.
SizeScreen([220,100]);;
Print("GAP ",GAPInfo.Version,"\n");
P1Census:=function(n)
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
P1Graph:=function(p,e)
  local n,l,i,g,a,s,f,z,r,b,u,d,t,h,v,m,j,k,pr,tot,eq,sm,inside,stats,paths,ids,edges,cycs,exit,orderhist;
  Print("prime ",p," bound ",p^e,"\n");
  ids:=[[1,1]]; edges:=[[1,1]]; orderhist:=[];
  for k in [1..e] do
    n:=p^k;
    if p=2 then l:=P1Census(n); fi;
    tot:=0; eq:=[]; sm:=[]; inside:=0;
    stats:=List([1..8],x->0);
    for i in [1..NrSmallGroups(n)] do
      g:=SmallGroup(n,i);
      a:=fail;
      if p=2 and l[i]<>0 then s:=l[i];
      else a:=AutomorphismGroup(g); s:=Size(a); fi;
      if p=2 and (l[i]=0)<>IsCyclic(g) then Error("cyclic skip"); fi;
      if p=2 and not IsCyclic(g) and s<n then Error("unexpected shrinker"); fi;
      pr:=s=p^LogInt(s,p);
      if pr then
        tot:=tot+1;
        Add(orderhist,LogInt(s,p));
        if s=n then Add(eq,i); elif s<n then Add(sm,i); fi;
        Add(ids,[n,i]);
        if s<=p^e then
          if a=fail then a:=AutomorphismGroup(g); fi;
          if Size(a)<>s then Error("wrong image order"); fi;
          Add(edges,IdGroup(Image(IsomorphismPermGroup(a))));
          inside:=inside+1;
        else Add(edges,fail); fi;
      fi;
      if NilpotencyClassOfGroup(g)<>3 then continue; fi;
      z:=Centre(g);
      if Exponent(z)<>p then continue; fi;
      r:=LogInt(Size(z),p);
      if r<2 then continue; fi;
      stats[1]:=stats[1]+1;
      if pr then stats[2]:=stats[2]+1; fi;
      if s mod n<>0 then Error("divisibility"); fi;
      f:=FrattiniSubgroup(g);
      if not IsSubgroup(f,z) then
        stats[3]:=stats[3]+1;
        if s mod (p*n)<>0 then Error("split"); fi;
        continue;
      fi;
      d:=LogInt(Index(g,f),p);
      b:=UpperCentralSeries(g)[2];
      if not IsSubgroup(b,f) then Error("Phi outside B"); fi;
      u:=LogInt(Index(b,z),p);
      t:=r*d-u;
      v:=LogInt(Index(f,z),p);
      m:=(d+r)*v-r*Binomial(d,2);
      if m>0 and s mod (p^m)<>0 then Error("shift bound"); fi;
      if t<0 or s mod (p^t*Index(g,z))<>0 then Error("central bound"); fi;
      if b<>f then
        stats[4]:=stats[4]+1;
        if t<r then Error("non-Frattini"); fi;
      fi;
      if t=r then stats[5]:=stats[5]+1; fi;
      if t<r then
        stats[6]:=stats[6]+1;
        if d=2 then
          stats[7]:=stats[7]+1;
          if [r,u]<>[2,3] or s mod (Size(b)^2)<>0 then Error("two generators"); fi;
        else
          if s mod (Index(g,z)*p^((d-1)*u-r*Binomial(d,2)))<>0 then Error("derivation bound"); fi;
        fi;
        if s mod (p*n)<>0 then Error("strict"); fi;
      fi;
      if s=n then
        stats[8]:=stats[8]+1;
        if a=fail then a:=AutomorphismGroup(g); fi;
        h:=Image(IsomorphismPcGroup(a));
        if t<>r or NilpotencyClassOfGroup(h)<>2 or Size(Centre(h))<p^(r*d) then Error("equality"); fi;
      fi;
    od;
    Print("n=",n," total=",NrSmallGroups(n)," pAut=",tot," imagesInRange=",inside," equal=",eq," smaller=",sm," stats=",stats,"\n");
  od;
  cycs:=[]; exit:=0;
  for i in [1..Length(ids)] do
    paths:=[]; j:=i;
    while j<>fail and not j in paths do
      Add(paths,j);
      if edges[j]=fail then j:=fail; else j:=Position(ids,edges[j]); fi;
    od;
    if j=fail then exit:=exit+1;
    elif i=j then Add(cycs,List(paths,k->ids[k])); fi;
  od;
  Print("Aut order exponents (inputs n>1): ",Collected(orderhist),"\n");
  Print("vertices including 1=",Length(ids)," exiting=",exit," cycles (all rotations)=",cycs,"\n");
  if ForAny(cycs,x->Length(x)>1) then Error("cycle"); fi;
end;;
Print("stats: class3 elemZ rank>=2; of those pAut; split; nonsplit B>Phi; nonsplit t=r; nonsplit t<r; of last d=2; equality\n");
P1Graph(5,4);
P1Graph(3,6);
P1Graph(2,8);
Print("DONE\n");
QUIT;
