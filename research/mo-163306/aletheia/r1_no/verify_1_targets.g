SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

CheckTarget := function(n, id)
  local P,A,f,Ks,Ms,Ns,N,i,q,Gs,ids,ab,nds,mds,phi,der,c1,c2,seen,props;
  P:=SmallGroup(n,id); der:=DerivedSubgroup(P);
  f:=NaturalHomomorphismByNormalSubgroup(P,der); A:=Image(f); phi:=FrattiniSubgroup(P);
  Ms:=Set(List(GQuotients(A,CyclicGroup(4)),q->PreImage(f,Kernel(q))));
  Ns:=Set(List(GQuotients(A,ElementaryAbelianGroup(4)),q->PreImage(f,Kernel(q))));
  Ks:=List(Ms,M->ClosureGroup(M,phi)); mds:=List(Ms,IdGroup);
  c1:=0; c2:=0; seen:=[];
  for N in Ns do
    nds:=IdGroup(N);
    if not nds in mds then continue; fi;
    q:=NaturalHomomorphismByNormalSubgroup(P,N);
    Gs:=List(Filtered(AsList(Image(q)),x->not IsOne(x)),x->PreImage(q,Group(x)));
    ids:=List(Gs,IdGroup); ab:=List(Gs,AbelianInvariants);
    for i in Filtered([1..Length(Ms)],j->mds[j]=nds) do
      if Length(Set(ids))=3 then
        if IsSubgroup(Ks[i],N) then
          c1:=c1+1;
          if c1=1 then
            Print("CASE1ALLDISTINCT ",[n,id]," M,N=",nds," K=",IdGroup(Ks[i])," G=",ids,"\n");
          fi;
        else c2:=c2+1; fi;
      fi;
      if not IsSubgroup(Ks[i],N) then
        props:=[];
        if Length(Set(ab))=1 then Add(props,"ab-all-same"); fi;
        if n=64 and id in [61,62]
          and Length(Set(List(Gs,H->AbelianInvariants(DerivedSubgroup(H)))))=1 then
          Add(props,"derived-all-same");
        fi;
        if not IsEmpty(props) and not props in seen then
          Add(seen,props);
          Print("CASE2 ",[n,id]," ",props," M,N=",nds," exp(P')=",Exponent(der),
            " |P:Phi|=",Index(P,phi)," G=",ids," Gab=",ab,
            " Gderived=",List(Gs,H->AbelianInvariants(DerivedSubgroup(H))),"\n");
        fi;
      fi;
    od;
  od;
  return [c1,c2];
end;;

targets := [[32,24],[64,58],[64,61],[64,62],[64,86],[64,195],
  [128,78],[128,85],[128,181],[128,182],[128,304],[128,305],[128,306],
  [128,483],[128,484],[128,486],[128,489],[128,527],[128,528],[128,531],
  [128,543],[128,545],[128,559],[128,630],[128,631],[128,696],[128,840],[128,853],
  [128,1000],[128,1002],[128,1010],[128,1015],[128,1044],[128,1074],[128,1076],
  [128,1077],[128,1604],[128,2153]];;
counts := List(targets,t->CheckTarget(t[1],t[2]));;
Print("ALL-DISTINCT CASE 1 AND CASE 2 ",Sum(counts)," FROM ",Length(targets)," TARGET GROUPS\n");
QUIT;
