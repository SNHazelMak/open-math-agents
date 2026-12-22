# Revision checks for N1: Sylow identification, off-cycle prime leakage,
# IdGroup availability on the recursion sample, and the order-64 shortlist.
SizeScreen([220,100]);;
Read("N1_check_lib.g");
Print("GAP ",GAPInfo.Version,"\n");

ConfirmBase:=function()
  local K,D,r,Q,A,imgs,elems,iq,S;
  K:=SmallGroup(120,36);
  D:=K; while CommutatorSubgroup(D,K)<>D do D:=CommutatorSubgroup(D,K); od;
  r:=NaturalHomomorphismByNormalSubgroup(K,D); Q:=Image(r);
  Print("(120,36) Q=",StructureDescription(Q)," Id=",IdGroup(Q),
        " |Aut K|=",Size(AutomorphismGroup(K)),"\n");
  Print("SmallGroup(8,2)=",StructureDescription(SmallGroup(8,2)),
        " SmallGroup(8,5)=",StructureDescription(SmallGroup(8,5)),"\n");
  Print("Aut(C3)=",StructureDescription(AutomorphismGroup(CyclicGroup(3))),
        " order ",Size(AutomorphismGroup(CyclicGroup(3))),"\n");
  K:=SmallGroup(6,1);
  Print("S3 complete=",Size(AutomorphismGroup(K))=6,"\n");
  K:=SmallGroup(10,1);
  D:=K; while CommutatorSubgroup(D,K)<>D do D:=CommutatorSubgroup(D,K); od;
  r:=NaturalHomomorphismByNormalSubgroup(K,D); Q:=Image(r); A:=AutomorphismGroup(K);
  elems:=Elements(Q);
  imgs:=List(GeneratorsOfGroup(A),a->PermList(List(elems,q->
    Position(elems,Image(r,Image(a,PreImagesRepresentative(r,q)))))));
  iq:=Size(Group(imgs));
  Print("D10 |Out|=",Size(A)/10," |image in Aut Q|=",iq," |Aut Q|=",
        Size(AutomorphismGroup(Q))," injective=",iq*Size(Centre(Q))*10=Size(A)*Size(Q),"\n");
end;;

# Recount IdGroup availability on the same sample as N1_check_recursion.g.
# For unavailable IDs, rebuild the fibre and the commuting K and R actions.
CountIds:=function()
  local jobs,job,kid,orders,K,D,rho,Q,n,i,P,N,pi,iota,G,AG,t,sz,unavail,tested,gens,X,pc,pa,el,R,A,vals,action,fibre;
  jobs:=[ [[6,1],[4,8,16]], [[24,12],[4,8]], [[20,3],[8,16]], [[42,1],[12,24]] ];
  for job in jobs do
    kid:=job[1]; orders:=job[2];
    K:=SmallGroup(kid[1],kid[2]);
    D:=LowerCentralSeries(K); D:=D[Length(D)];
    rho:=NaturalHomomorphismByNormalSubgroup(K,D); Q:=ImagesSource(rho);
    tested:=0; unavail:=[];
    for n in orders do
      for i in [1..NrSmallGroups(n)] do
        P:=SmallGroup(n,i);
        if not IsNilpotentGroup(P) then continue; fi;
        A:=AutomorphismGroup(P);
        X:=DirectProduct(K,P); pc:=Projection(X,1); pa:=Projection(X,2);
        for N in Filtered(NormalSubgroups(P),N->Index(P,N)=Size(Q)) do
          pi:=NaturalHomomorphismByNormalSubgroup(P,N);
          iota:=IsomorphismGroups(ImagesSource(pi),Q);
          if iota=fail then continue; fi;
          pi:=pi*iota;
          el:=Elements(P);
          vals:=List(el,x->Image(pi,x));
          action:=function(v,a) return List(el,x->v[Position(el,Image(Inverse(a),x))]); end;
          R:=Stabilizer(A,vals,action);
          fibre:=Filtered(Elements(X),x->Image(rho,Image(pc,x))=Image(pi,Image(pa,x)));
          G:=Subgroup(X,fibre);
          AG:=AutomorphismGroup(G); sz:=Size(AG); tested:=tested+1;
          if sz<>Size(K)*Size(R) then Error("order mismatch"); fi;
          if not IdGroupsAvailable(sz) then
            Add(unavail,sz);
            gens:=List(GeneratorsOfGroup(K),k->PermList(List(fibre,x->
              Position(fibre,x^Image(Embedding(X,1),k)))));
            Append(gens,List(GeneratorsOfGroup(R),a->PermList(List(fibre,x->
              Position(fibre,Image(Embedding(X,1),Image(pc,x))*
                             Image(Embedding(X,2),Image(a,Image(pa,x))))))));
            if Size(Group(gens))<>sz then Error("action does not fill Aut"); fi;
          fi;
        od;
      od;
    od;
    Print("K=",kid," tested=",tested," ID-unavailable=",Length(unavail)," ",
          Collected(unavail),"\n");
  od;
end;;

LiftOrder:=function(P,N)
  local a,s,pi,q;
  a:=AutomorphismGroup(P);
  s:=Stabilizer(a,N,function(n,x) return Image(x,n); end);
  pi:=NaturalHomomorphismByNormalSubgroup(P,N); q:=Image(pi);
  return Length(Orbit(s,GeneratorsOfGroup(q),function(t,x)
     return List(t,g->Image(pi,Image(x,PreImagesRepresentative(pi,g)))); end));
end;;

Shortlist:=function()
  local ids,i,P,A,Ns,orbit,N,m,step,l,row,kept,dropped;
  ids:=[60,62,71,72,95,96,202,203,204,205,207,251];
  kept:=[]; dropped:=[];
  for i in ids do
    P:=SmallGroup(64,i); A:=AutomorphismGroup(P);
    Ns:=Filtered(NormalSubgroups(P),N->Size(N)=8 and IdGroup(P/N)=[8,3]);
    for orbit in Orbits(A,Ns,function(n,x) return Image(x,n); end) do
      N:=orbit[1]; m:=Length(orbit);
      if not N1NodeOK(P,N) or IsSubgroup(Centre(P),N) or
         not ForAny(Elements(Centre(P)),z->Order(z)=2 and not z in N) or
         LiftOrder(P,N)<>4 then continue; fi;
      step:=N1Step(P,N);
      if step.status<>"ok" then Error("successor missing"); fi;
      l:=LiftOrder(step.P,step.N);
      row:=[i,m,Size(step.P),l,IsSubgroup(Centre(step.P),step.N)];
      if l=4 then Add(kept,row); else Add(dropped,row); fi;
      Print("orbit ",row,"\n");
    od;
  od;
  Print("kept orbits=",kept," dropped=",dropped,"\n");
  Print("kept kernels=",Sum(kept,r->r[2])," dropped kernels=",Sum(dropped,r->r[2]),"\n");
end;;

ConfirmBase();
CountIds();
Shortlist();
Print("DONE\n");
QUIT;
