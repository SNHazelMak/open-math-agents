SizeScreen([4000,24]);;
CyclicChecks:=function(type)
  local y,b,a,i,p,inv,diff,rank,u,st,c,s,x,q,k,l,n,order8,order4,d,e,all,ps,alpha;
  y:=AbelianGroup(IsPcGroup,type); b:=FrattiniSubgroup(y);
  a:=AutomorphismGroup(y); i:=NiceMonomorphism(a); p:=NiceObject(a);
  inv:=g->PreImagesRepresentative(i,g);
  diff:=function(t,h)
    return Subgroup(y,List(GeneratorsOfGroup(h),w->w^-1*Image(t,w)));
  end;
  rank:=h->LogInt(Index(ClosureGroup(b,h),b),2);
  order8:=[]; order4:=[]; n:=0;
  for u in AllSubgroups(y) do
    if Index(y,u)<>4 or not IsSubgroup(u,b) then continue; fi;
    st:=Stabilizer(p,u,function(h,g) return Image(inv(g),h); end);
    st:=SubgroupProperty(st,g->IsSubgroup(u,diff(inv(g),y)));
    for c in ConjugacyClasses(st) do
      if 4 mod Order(Representative(c))<>0 then continue; fi;
      s:=inv(Representative(c)); x:=diff(s,y); q:=diff(s,u);
      k:=ClosureGroup(diff(s,q),FrattiniSubgroup(q));
      if type[1]=4 and Size(q)=8 and x=q and rank(x)=Length(type)-3 then
        if Size(k)<4 or not IsSubgroup(k,b) or Size(diff(s^2,q))=1 then Error("long chain"); fi;
        Add(order8,[AbelianInvariants(q),Size(k),Size(diff(s^2,q))]);
      fi;
      if Size(q)<>4 or rank(q)<>1 or rank(x)<>1 or not IsCyclic(u/q) then continue; fi;
      if type[1]=8 then
        if Exponent(u)<>8 then continue; fi;
        all:=Filtered(Elements(y),z->Image(s,z)=z and z in u and not z in q);
        ps:=Set(Elements(y),z->z*Image(s^2,z));
        if Intersection(all,ps)=[] then continue; fi;
        if q<>x or q<>Omega(u,2,1) then Error("fixed norm"); fi;
      fi;
      if k<>Intersection(b,q) or Size(k)<>2 then Error("next layer"); fi;
      for d in Elements(u) do
        if d^2 in q then continue; fi;
        e:=d^-1*Image(s,d);
        if e in k then Error("f"); fi;
        if type[1]=4 and (Order(d)<>4 or d^2 in b and d^2 in q) then Error("U"); fi;
        if type[1]=8 and (Order(d)<>8 or d^4<>First(Elements(k),x->Order(x)=2)) then Error("d"); fi;
        n:=n+1;
      od;
      Add(order4,[AbelianInvariants(q),Size(x)]);
    od;
  od;
  Print(type," q8=",Collected(order8)," q4=",Collected(order4)," d tests=",n,"\n");
end;;
for ty in [[4,4,2,2],[8,2,2,2],[4,2,2,2,2]] do CyclicChecks(ty); od;
Print("DONE modules\n");
QUIT;
