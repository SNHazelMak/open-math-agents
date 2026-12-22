SizeScreen([220,100]);;
Print("GAP ",GAPInfo.Version,"\n");
AuditK:=function()
  local n,i,K,D,r,Q,A,imgs,iq,ok,success,total,types,out,elems;
  total:=0; ok:=0; success:=[]; types:=[];
  for n in [2..120] do
    for i in [1..NrSmallGroups(n)] do
      K:=SmallGroup(n,i);
      if Size(Centre(K))<>1 then continue; fi;
      D:=K;
      while CommutatorSubgroup(D,K)<>D do D:=CommutatorSubgroup(D,K); od;
      r:=NaturalHomomorphismByNormalSubgroup(K,D); Q:=Image(r); A:=AutomorphismGroup(K);
      total:=total+1;
      Append(types,List(PrimeDivisors(Size(Q)),p->StructureDescription(SylowSubgroup(Q,p))));
      if [n,i] in [[10,1],[6,1]] or Size(Q)=8 then
        Print("K=",[n,i]," Q=",StructureDescription(Q)," |Out K|=",Size(A)/n,"\n");
      fi;
      if Size(A)=n then Add(success,[n,i]); continue; fi;
      elems:=Elements(Q);
      imgs:=List(GeneratorsOfGroup(A),a->PermList(List(elems,q->
          Position(elems,Image(r,Image(a,PreImagesRepresentative(r,q)))))));
      iq:=Size(Group(imgs));
      if iq*Size(Centre(Q))*n=Size(A)*Size(Q) then
        ok:=ok+1;
        if not IsAbelian(Q) then
          Add(success,[n,i]);
          Print("  |image|=",iq," |Aut Q|=",Size(AutomorphismGroup(Q)),"\n");
        fi;
      fi;
    od;
  od;
  Print("centreless=",total," incomplete injective=",ok," survivors=",success,"\n");
  Print("Sylow types=",Collected(types),"\n");
end;;
AuditK();

# For abelian Q the expected group acts as K by conjugation in the first
# coordinate and R on the second. Construct these permutations on the fibre.
AuditFibres:=function(kid,orders)
  local K,D,r,Q,n,i,P,N,pi,t,A,X,el,R,vals,ker,sz,fibre,ag,gens,pc,pa,
        tests,big,ordersSkipped,unlift,lam,action,S;
  K:=SmallGroup(kid[1],kid[2]); D:=K;
  while CommutatorSubgroup(D,K)<>D do D:=CommutatorSubgroup(D,K); od;
  r:=NaturalHomomorphismByNormalSubgroup(K,D); Q:=Image(r);
  if not IsAbelian(Q) then Error("requires abelian base"); fi;
  tests:=0; big:=0; ordersSkipped:=[]; unlift:=0;
  for n in orders do
    for i in [1..NrSmallGroups(n)] do
      P:=SmallGroup(n,i);
      if not IsNilpotentGroup(P) then continue; fi;
      A:=AutomorphismGroup(P); X:=DirectProduct(K,P);
      pc:=Projection(X,1); pa:=Projection(X,2);
      for N in NormalSubgroups(P) do
        if Index(P,N)<>Size(Q) then continue; fi;
        pi:=NaturalHomomorphismByNormalSubgroup(P,N);
        t:=IsomorphismGroups(Image(pi),Q);
        if t=fail then continue; fi;
        pi:=pi*t;
        el:=Elements(P);
        vals:=List(el,x->Image(pi,x));
        action:=function(v,a) return List(el,x->v[Position(el,Image(Inverse(a),x))]); end;
        R:=Stabilizer(A,vals,action);
        S:=Stabilizer(A,N,function(N,a) return Image(a,N); end);
        if Size(S)/Size(R)<>Size(AutomorphismGroup(Q)) then unlift:=unlift+1; fi;
        fibre:=Filtered(Elements(X),x->Image(r,Image(pc,x))=Image(pi,Image(pa,x)));
        ag:=AutomorphismGroup(Subgroup(X,fibre));
        sz:=Size(ag); tests:=tests+1;
        if sz<>Size(K)*Size(R) then Error("recursion order counterexample"); fi;
        if not IdGroupsAvailable(sz) then
          big:=big+1; Add(ordersSkipped,sz);
          gens:=List(GeneratorsOfGroup(K),k->PermList(List(fibre,x->
            Position(fibre,x^Image(Embedding(X,1),k)))));
          Append(gens,List(GeneratorsOfGroup(R),a->PermList(List(fibre,x->
            Position(fibre,Image(Embedding(X,1),Image(pc,x))*
                           Image(Embedding(X,2),Image(a,Image(pa,x))))))));
          if Size(Group(gens))<>sz then Error("action counterexample"); fi;
        fi;
      od;
    od;
  od;
  Print("K=",kid," cases=",tests," ID unavailable=",big," ",Collected(ordersSkipped),
        " proper lifting group=",unlift,"\n");
end;;
AuditFibres([6,1],[4,8,16]);
AuditFibres([24,12],[4,8]);
AuditFibres([20,3],[8,16]);
AuditFibres([42,1],[12,24]);
Print("DONE\n");
QUIT;
