SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Checks of Lemma 4 / Lemma 5 / Lemma 6 (draft_1.md, central elementary regime CE):
# R=M'N' central, exp R<=2, t in N\K with t^4=1.
bad := 0;; cnt := 0;; cntc2 := 0;; stats := [0,0,0];;
failx := function(s,id) bad := bad+1; Print("FAIL ",s," ",id,"\n"); end;;
scan := function(n,ids,tlimit)
  local i,p,pd,ab,q,ms,ns,m,g,d,k,r,ts,t,u,c,gs,gv,uv,cv,Z,phiD,c2,I,k2,cosv,x,cnt0,cnt1,O2,start,flags,allc2;
  start := Runtime();
  for i in ids do
    if Runtime()-start > tlimit then Print("time limit at id ",i,"\n"); return; fi;
    p := SmallGroup(n,i);
    pd := DerivedSubgroup(p);
    ab := NaturalHomomorphismByNormalSubgroup(p,pd);
    q := Image(ab);
    if Exponent(q)<4 or Length(AbelianInvariants(q))<3 then continue; fi;
    Z := Centre(p);
    ms := Set(List(GQuotients(q,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns := Set(List(GQuotients(q,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    for g in ns do for m in ms do
      d := Intersection(m,g);
      if Index(p,d)<>16 then continue; fi;
      r := ClosureGroup(DerivedSubgroup(m),DerivedSubgroup(g));
      if not (IsSubgroup(Z,r) and Exponent(r)<=2) then continue; fi;
      k := First(MaximalSubgroups(p),x->IsSubgroup(x,m));
      ts := Filtered(AsList(g),x->not x in k and IsOne(x^4));
      if ts=[] then continue; fi;
      t := ts[1]; cnt := cnt+1;
      # Lemma 4(a): squares of D central
      if ForAny(AsList(d),x->not x^2 in Z) then failx("D2",[n,i]); fi;
      for u in AsList(m) do
        c := Comm(u,t);
        if (t^2*u)^2 <> u^2*Comm(u,t^2) then failx("sq2",[n,i]); fi;
        if (t*u)^4 <> u^4*c^2 then failx("p4a",[n,i]); fi;
        if (t^-1*u)^4 <> u^4*c^2 then failx("p4b",[n,i]); fi;
        if not IsOne(c^4) then failx("c4",[n,i]); fi;
        if (t^2*u)^4 <> u^4 then failx("p4c",[n,i]); fi;
      od;
      I := X->Number(X,x->IsOne(x^2));
      if I(List(AsList(d),x->t^2*x)) <> I(AsList(d)) then failx("I20",[n,i]); fi;
      phiD := Set(List(AsList(d),x->x^4));
      if Agemo(g,2,2) <> Group(Concatenation([One(p)],phiD)) then failx("O2N",[n,i]); fi;
      c2 := X->Number(X,x->IsOne(x^4));
      k2 := c2(AsList(d));
      if c2(AsList(g)) <> 4*k2 then failx("c2N",[n,i]); fi;
      # phi(M)=phi(D) iff c2(M)=c2(N)
      if (Set(List(AsList(m),x->x^4))=phiD) <> (c2(AsList(m))=c2(AsList(g))) then failx("phiM",[n,i]); fi;
      gs := Filtered(MaximalSubgroups(p),x->IsSubgroup(x,g));
      flags := [];
      for gv in gs do
        uv := First(AsList(Intersection(gv,m)),x->not x in d);
        cv := Comm(uv,t);
        cosv := List(AsList(d),x->uv*x);
        cnt0 := c2(cosv);
        cnt1 := Number(cosv,x->x^4=cv^2);
        if c2(AsList(gv)) <> c2(AsList(g)) + 2*cnt0 + 2*cnt1 then failx("c2Gv",[n,i]); fi;
        O2 := Agemo(gv,2,2);
        if O2 <> Group(Concatenation([One(p),cv^2,uv^4],phiD)) then failx("O2Gv_gen",[n,i]); fi;
        if c2(AsList(m))=c2(AsList(g)) and O2 <> Group(Concatenation([One(p),cv^2],phiD)) then failx("O2Gv",[n,i]); fi;
        Add(flags, cv^2 in phiD);
      od;
      if c2(AsList(m))=c2(AsList(g)) then
        cntc2 := cntc2+1;
        if Size(Set(List(gs,x->c2(AsList(x)))))=1 then
          if Size(Set(flags))<>1 then failx("dichotomy",[n,i]); fi;
          if ForAll(flags,x->x) then stats[1]:=stats[1]+1; else stats[2]:=stats[2]+1; fi;
        else stats[3]:=stats[3]+1; fi;
      fi;
    od; od;
  od;
end;;
scan(32,[1..NrSmallGroups(32)],100000);
Print("after 32: configs=",cnt," c2MN=",cntc2," [all,none,unequal]=",stats," bad=",bad,"\n");
scan(64,[1..NrSmallGroups(64)],200000);
Print("after 64: configs=",cnt," c2MN=",cntc2," [all,none,unequal]=",stats," bad=",bad,"\n");
scan(128,[1..2328],200000);
Print("after 128: configs=",cnt," c2MN=",cntc2," [all,none,unequal]=",stats," bad=",bad,"\n");
QUIT;

