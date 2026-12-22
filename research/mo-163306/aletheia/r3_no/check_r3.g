SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Checks for round-3 NO draft 1.
# (a) common central derived F=M'=N' (|F|=4) with G_v' = F x <q(v)> elementary of order 8:
#     gamma3(G_v) = [q(v),G_v];  Z(G_v) cap G_v' = F iff gamma3(G_v)<>1, else G_v';
#     A additive, B quadratic with polar [q(v),q(w)].
# (b) distinct Klein-four derived groups H=M', F=N', |P'|=8, M,N class 2, [H,N]=J, all G_v'=P':
#     Z(G_v) cap G_v' = F if [F,u_v]=1 and = J otherwise.
# (c) R=M'N' central of exponent 2: S={x in K : x^4=1} is a subgroup (Lemma 2 for K).
bad := 0;; cnt := [0,0,0,0];;
check := function(test,label)
  if not test then bad := bad+1; Print("FAIL ",label,"\n"); fi;
end;;
third := G -> CommutatorSubgroup(DerivedSubgroup(G),G);;
scan := function(n,ids)
  local i,p,pd,ab,q,ms,ns,m,g,gs,d,k,t,u,h,f,r,c,j,v,gv,gd,zz,g3,A,B,S,kk,lam,jj,o;
  for i in ids do
    p := SmallGroup(n,i);
    pd := DerivedSubgroup(p);
    if Size(pd)<8 then continue; fi;
    ab := NaturalHomomorphismByNormalSubgroup(p,pd);
    q := Image(ab);
    if Exponent(q)<4 or Length(AbelianInvariants(q))<3 then continue; fi;
    ms := Set(List(GQuotients(q,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns := Set(List(GQuotients(q,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    for g in ns do
      f := DerivedSubgroup(g);
      if Size(f)<>4 then continue; fi;
      gs := Filtered(MaximalSubgroups(p),x->IsSubgroup(x,g));
      for m in ms do
        d := Intersection(m,g);
        if Index(p,d)<>16 then continue; fi;
        h := DerivedSubgroup(m);
        if Size(h)<>4 then continue; fi;
        k := First(MaximalSubgroups(p),x->IsSubgroup(x,m));
        t := First(g,x->not x in k);
        u := List(gs,x->First(Intersection(m,x),y->not y in d));
        # order the lifts so that u[3] = u[1]*u[2] (coset of the third line)
        u[3] := u[1]*u[2];
        gs := List(u,y->First(gs,x->y in x));
        r := ClosureGroup(f,h);
        # (c)
        if IsSubgroup(Centre(p),r) and Exponent(r)<=2 then
          kk := Filtered(AsList(k),x->IsOne(x^4));
          check(Size(Group(kk))=Length(kk),["(c)",n,i]); cnt[3]:=cnt[3]+1;
        fi;
        c := List(u,x->Comm(t,x));
        # (a)
        if h=f and IsSubgroup(Centre(p),f) then
          gd := List(gs,DerivedSubgroup);
          if ForAll([1..3],v->Size(gd[v])=8 and Exponent(gd[v])=2 and gd[v]=ClosureGroup(f,c[v])) then
            cnt[1] := cnt[1]+1;
            for v in [1..3] do
              g3 := third(gs[v]);
              check(g3=Group(Concatenation([One(p)],List(GeneratorsOfGroup(gs[v]),y->Comm(c[v],y)))),["(a) g3",n,i]);
              zz := Intersection(Centre(gs[v]),gd[v]);
              if IsTrivial(g3) then check(zz=gd[v],["(a) Z1",n,i]);
              else check(zz=f,["(a) Z2",n,i]); fi;
            od;
            A := List(c,x->Comm(x,t));
            B := List([1..3],v->Comm(c[v],u[v]));
            check(A[3]=A[1]*A[2],["(a) A",n,i]);
            check(B[3]=B[1]*B[2]*Comm(c[1],c[2]),["(a) B",n,i]);
          fi;
        fi;
        # (b)
        jj := Intersection(h,f);
        if h<>f and Size(jj)=2 and Size(pd)=8 and r=pd and IsAbelian(third(m)) and IsTrivial(third(m))
           and IsTrivial(third(g)) and CommutatorSubgroup(h,g)=jj
           and ForAll(gs,x->DerivedSubgroup(x)=pd) then
          cnt[2] := cnt[2]+1;
          for v in [1..3] do
            zz := Intersection(Centre(gs[v]),pd);
            if ForAll(f,x->IsOne(Comm(x,u[v]))) then check(zz=f,["(b) F",n,i]);
            else check(zz=jj,["(b) J",n,i]); fi;
          od;
        fi;
      od;
    od;
  od;
end;;

