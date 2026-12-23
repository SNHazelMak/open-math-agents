SizeScreen([4000,24]);;

Rank413:=function(type)
  local y,b,a,i,p,inv,diff,rank,u,st,c,s,x,q,k,n,d,e,ps,orders,
        z,h,t,good,sp,nn,counts;
  y:=AbelianGroup(IsPcGroup,type); b:=FrattiniSubgroup(y);
  a:=AutomorphismGroup(y); i:=NiceMonomorphism(a); p:=NiceObject(a);
  inv:=g->PreImagesRepresentative(i,g);
  diff:=function(t,h)
    return Subgroup(y,List(GeneratorsOfGroup(h),w->w^-1*Image(t,w)));
  end;
  rank:=h->LogInt(Index(ClosureGroup(b,h),b),2);
  orders:=[]; n:=0; nn:=0; counts:=[0,0,0,0];
  for z in AllSubgroups(y) do
    if Index(y,z)<>4 or not IsCyclic(y/z) then continue; fi;
    h:=Omega(z,2,1);
    if Size(FrattiniSubgroup(z))=2 then
      if h<>Omega(y,2,1) then Error("mixed torsion"); fi;
      for t in Elements(y) do
        if t^2 in z then continue; fi;
        if t^4 in FrattiniSubgroup(z) then Error("fourth power"); fi;
        if type[1]=16 and Order(t^4)<>4 then Error("long fourth"); fi;
        counts[1]:=counts[1]+1;
      od;
    fi;
    if rank(h)>=2 then
      for q in AllSubgroups(h) do
        if Size(q)<>4 or rank(q)<>2 then continue; fi;
        n:=n+1;
        if IsCyclic(z/q) and (AbelianInvariants(z)<>[2,2,8] or Size(z/q)<>8) then Error("cyclic residual"); fi;
      od;
    fi;
    if type[1]<>16 and Size(FrattiniSubgroup(z))=2 and rank(h)>=3 then Error("regular exception"); fi;
  od;
  for u in AllSubgroups(y) do
    if Index(y,u)<>4 or not IsSubgroup(u,b) then continue; fi;
    st:=Stabilizer(p,u,function(h,g) return Image(inv(g),h); end);
    st:=SubgroupProperty(st,g->IsSubgroup(u,diff(inv(g),y)));
    for c in ConjugacyClasses(st) do
      if 4 mod Order(Representative(c))<>0 then continue; fi;
      s:=inv(Representative(c)); x:=diff(s,y); q:=diff(s,u);
      if Size(q)<>4 or rank(q)<>1 or rank(x)<>1 then continue; fi;
      k:=ClosureGroup(diff(s,q),FrattiniSubgroup(q));
      if IsCyclic(u/q) then
        if type[1]=16 then
          ps:=Set(Elements(y),z->z*Image(s^2,z));
          good:=Filtered(ps,z->Image(s,z)=z and z in u and not z^2 in q);
          if Length(good)=0 then continue; fi;
          if q<>x or q<>Omega(u,2,1) then Error("fixed norm"); fi;
        fi;
        if k<>Intersection(b,q) or Size(k)<>2 then Error("next layer"); fi;
        sp:=ClosureGroup(b,Omega(y,2,1));
        for d in Elements(u) do
          if d^4 in q then continue; fi;
          e:=d^-1*Image(s,d);
          if e in k or Order(d)<>type[1] then Error("generator"); fi;
          if IsCyclic(q) and e in sp then Error("short vector"); fi;
          if IsCyclic(q) then counts[2]:=counts[2]+1; fi;
        od;
        if IsElementaryAbelian(q) then
          for d in Elements(u) do
            if d^4 in q then continue; fi;
            e:=d^-1*Image(s,d);
            if Order(d)<>type[1] or e in k then Error("cyclic generator"); fi;
            nn:=nn+1;
          od;
        fi;
        Add(orders,["cyclic",AbelianInvariants(u),AbelianInvariants(q),Size(x),Size(k)]);
      fi;
    od;
  od;
  Print(type," projected planes ",n," generators ",nn," mixed fourth and cyclic short tests ",counts{[1,2]}," classes ",Collected(orders),"\n");
end;;
for ty in [[16,2,2,2],[8,4,2,2],[4,4,4,2]] do Rank413(ty); od;
Centers413:=function()
  local k,p,v,n,u,w,s,a,h,l,d,m;
  k:=GF(2); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x)); n:=0;
  for s in p do for a in v do
    if not IsZero(s) and RankMat([s,a])<>2 then continue; fi;
    for l in v do
      m:=List(v,x->(x*l)*(s+a));
      if Number(m,IsZero)<>1 or Length(Set(m))<>2 then Error("centre"); fi;
      n:=n+1;
    od;
  od; od;
  Print("centre comparisons ",n,"\n");
end;;
Centers413();
Print("DONE rankfour\n");
QUIT;
