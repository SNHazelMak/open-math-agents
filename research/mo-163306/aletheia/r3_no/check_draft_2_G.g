SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Check Corollary G identities: R=M'N' central, exp R<=2, t in N\K with t^4=1:
#  u -> [t^2,u] is a homomorphism M -> R killing D, and [t^2,u] = c^2 [c,t] with c=[u,t] (c in D);
#  beta_{td} = beta_t * gamma_d when (td)^4=1.
bad := 0;; cnt := 0;;
scan := function(n,ids)
  local i,p,pd,ab,q,ms,ns,m,g,d,k,r,ts,t,u,c,b,dd;
  for i in ids do
    p := SmallGroup(n,i);
    pd := DerivedSubgroup(p);
    ab := NaturalHomomorphismByNormalSubgroup(p,pd);
    q := Image(ab);
    if Exponent(q)<4 or Length(AbelianInvariants(q))<3 then continue; fi;
    ms := Set(List(GQuotients(q,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns := Set(List(GQuotients(q,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    for g in ns do for m in ms do
      d := Intersection(m,g);
      if Index(p,d)<>16 then continue; fi;
      r := ClosureGroup(DerivedSubgroup(m),DerivedSubgroup(g));
      if not (IsSubgroup(Centre(p),r) and Exponent(r)<=2) then continue; fi;
      k := First(MaximalSubgroups(p),x->IsSubgroup(x,m));
      ts := Filtered(AsList(g),x->not x in k and IsOne(x^4));
      if ts=[] then continue; fi;
      t := ts[1]; cnt := cnt+1;
      for u in GeneratorsOfGroup(m) do
        c := Comm(u,t);
        if not (c in d and Comm(t^2,u) in r and Comm(t^2,u)=c^2*Comm(c,t)) then bad:=bad+1; Print("FAIL formula ",[n,i],"\n"); fi;
      od;
      if ForAny(GeneratorsOfGroup(d),x->Comm(t^2,x)<>One(p)) then bad:=bad+1; Print("FAIL D ",[n,i],"\n"); fi;
      for dd in Filtered(GeneratorsOfGroup(d),x->IsOne((t*x)^4)) do
        for u in GeneratorsOfGroup(m) do
          if Comm((t*dd)^2,u)<>Comm(t^2,u)*Comm(dd^2,u) then bad:=bad+1; Print("FAIL shift ",[n,i],"\n"); fi;
        od;
      od;
    od; od;
  od;
end;;
scan(64,[1..NrSmallGroups(64)]);
Print("after 64: configs=",cnt," bad=",bad,"\n");
scan(128,[1..300]);
Print("after 128 (1..300): configs=",cnt," bad=",bad,"\n");
QUIT;
