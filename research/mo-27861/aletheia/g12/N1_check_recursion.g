# N1 check 3: (a) the exact recursion Aut(K x_Q P) = K x_Q T_Q(P) for complete K, on examples;
#             (b) for all centreless K of order <= 120: completeness and injectivity of Out(K) -> Out(Q).
SizeScreen([220,100]);;
Read("N1_check_lib.g");
Print("GAP ",GAPInfo.Version,"\n");

FibreProd:=function(K,rho,P,pi)
  local D,e1,e2,gens,k,F;
  D:=DirectProduct(K,P); e1:=Embedding(D,1); e2:=Embedding(D,2);
  gens:=Concatenation(List(GeneratorsOfGroup(Kernel(rho)),k->Image(e1,k)),
                      List(GeneratorsOfGroup(Kernel(pi)),x->Image(e2,x)));
  for k in GeneratorsOfGroup(K) do
    Add(gens,Image(e1,k)*Image(e2,PreImagesRepresentative(pi,Image(rho,k))));
  od;
  F:=Subgroup(D,gens);
  if Size(F)*Size(ImagesSource(rho))<>Size(K)*Size(P) then Error("fibre"); fi;
  return F;
end;;

# T_Q(P) for the cover pi : P -> Q, with its projection to Q (same construction as N1Step).
TWithProj:=function(P,pi)
  local N,Q,A,S,qen,act,ah,R,en,np,nq,pa,qp,gens,imgs,x,T,proj,iso;
  N:=Kernel(pi); Q:=ImagesSource(pi);
  A:=AutomorphismGroup(P);
  S:=Stabilizer(A,N,function(U,a) return Image(a,U); end);
  qen:=AsSSortedList(Q);
  act:=function(q,a) return Image(pi,Image(a,PreImagesRepresentative(pi,q))); end;
  ah:=ActionHomomorphism(S,qen,act);
  R:=Kernel(ah);
  en:=Enumerator(P); np:=Size(P); nq:=Size(Q);
  pa:=a->PermList(List([1..np],k->Position(en,Image(a,en[k]))));
  qp:=q->PermList(Concatenation([1..np],List([1..nq],k->np+PositionSorted(qen,qen[k]*q))));
  gens:=List(GeneratorsOfGroup(R),pa); imgs:=List(gens,g->One(Q));
  for x in GeneratorsOfGroup(P) do
    Add(gens,pa(ConjugatorAutomorphism(P,x))*qp(Image(pi,x))); Add(imgs,Image(pi,x));
  od;
  T:=Group(gens);
  proj:=GroupHomomorphismByImages(T,Q,gens,imgs);
  if proj=fail or Size(T)<>nq*Size(R) then Error("T"); fi;
  return rec(T:=T,proj:=proj,R:=R);
end;;

CheckRecursion:=function(kid,orders)
  local K,D,rho,Q,n,i,P,N,iota,pi,G,AG,t,F,a,b,tested,agree;
  K:=SmallGroup(kid[1],kid[2]);
  if Size(Centre(K))>1 or Size(AutomorphismGroup(K))<>Size(K) then
    Print("K=",kid," is not complete; skipped\n"); return;
  fi;
  D:=LowerCentralSeries(K); D:=D[Length(D)];
  rho:=NaturalHomomorphismByNormalSubgroup(K,D); Q:=ImagesSource(rho);
  tested:=0; agree:=0;
  for n in orders do
    for i in [1..NrSmallGroups(n)] do
      P:=SmallGroup(n,i);
      if not IsNilpotentGroup(P) then continue; fi;
      for N in Filtered(NormalSubgroups(P),N->Index(P,N)=Size(Q)) do
        pi:=NaturalHomomorphismByNormalSubgroup(P,N);
        iota:=IsomorphismGroups(ImagesSource(pi),Q);
        if iota=fail then continue; fi;
        pi:=pi*iota;
        G:=FibreProd(K,rho,P,pi);
        AG:=Image(IsomorphismPermGroup(AutomorphismGroup(G)));
        t:=TWithProj(P,pi);
        F:=FibreProd(K,rho,t.T,t.proj);
        tested:=tested+1;
        a:=Size(AG); b:=Size(F);
        if a=b and (not IdGroupsAvailable(a) or IdGroup(AG)=IdGroup(F)) then agree:=agree+1;
        else Print("MISMATCH K=",kid," P=",[n,i]," |N|=",Size(N)," ",[a,b],"\n"); fi;
      od;
    od;
  od;
  Print("K=",kid," Q=",IdGroup(Q)," cover orders ",orders,": covers tested ",tested,", agree ",agree,"\n");
end;;

CheckRecursion([6,1],[4,8,16]);
CheckRecursion([24,12],[4,8]);
CheckRecursion([20,3],[8,16]);
CheckRecursion([42,1],[12,24]);
CheckRecursion([72,40],[16,32]);

# (b) Out(K) -> Out(Q) for all centreless K of order <= 120 (non-prime-power orders).
RunOut:=function()
  local n,i,K,D,Q,hom,A,Inn,qen,ah,ker,complete,inj,bad,stat,nonab;
  complete:=[]; inj:=[]; bad:=[];
  for n in [2..120] do
    if IsPrimePowerInt(n) then continue; fi;
    for i in [1..NrSmallGroups(n)] do
      K:=SmallGroup(n,i);
      if Size(Centre(K))>1 then continue; fi;
      A:=AutomorphismGroup(K);
      if Size(A)=Size(K) then Add(complete,[n,i]); continue; fi;
      D:=LowerCentralSeries(K); D:=D[Length(D)];
      hom:=NaturalHomomorphismByNormalSubgroup(K,D); Q:=ImagesSource(hom);
      qen:=AsSSortedList(Q);
      ah:=ActionHomomorphism(A,qen,function(q,a) return Image(hom,Image(a,PreImagesRepresentative(hom,q))); end);
      ker:=Kernel(ah);
      Inn:=InnerAutomorphismsAutomorphismGroup(A);
      nonab:=ForAny(PrimeDivisors(Maximum(Size(Q),2)),p->not IsAbelian(SylowSubgroup(Q,p)));
      if IsSubset(Inn,ker) then Add(inj,[[n,i],StructureDescription(K),IdGroup(Q),nonab]);
      else Add(bad,[n,i]); fi;
    od;
  od;
  Print("complete K: ",Length(complete)," ",complete,"\n");
  Print("incomplete K with Out(K)->Out(Q) injective [id, name, Q, Q has nonabelian Sylow]: ",Length(inj),"\n",inj,"\n");
  Print("incomplete K with Out(K)->Out(Q) NOT injective (excluded): ",Length(bad),"\n",bad,"\n");
end;;
RunOut();
Print("DONE\n");
QUIT;
