SizeScreen([4000,24]);; LoadPackage("smallgrp");;
start:=Runtime();; cap:=330000;;
# ---------- T1: Lemma 1 (outer-action invariance), Lemma 1 formulas, Lemma 2 rank formulas, Lemma 3 centre fact
AutC:=rec();;
GetAut:=function(id)
  local key,Ds,A,iso;
  key:=Concatenation("a",String(id[1]),"_",String(id[2]));
  if not IsBound(AutC.(key)) then
    Ds:=SmallGroup(id); A:=AutomorphismGroup(Ds); iso:=IsomorphismPermGroup(A);
    AutC.(key):=rec(D:=Ds,A:=A,iso:=iso,AP:=Image(iso),
      inn:=List(GeneratorsOfGroup(Ds),a->Image(iso,ConjugatorAutomorphism(Ds,a))),reps:=[]);
  fi;
  return AutC.(key);
end;;
Lg:=function(n) return Log(n,2); end;;
fails:=[];; stats:=rec(ids:=0,ext:=0,classes:=0,compared:=0,l3:=0);;
TestExt:=function(G,D,typ)
  local id,c,f,Ds,lifts,auts,Asub,inv,r,found,x,y,z,PhiD,DM,E,B,Fz,rk,ok,cz;
  id:=IdGroup(D); c:=GetAut(id); Ds:=c.D;
  f:=IsomorphismGroups(D,Ds);
  PhiD:=FrattiniSubgroup(D); rk:=Lg(Index(D,PhiD));
  if typ="M" then
    lifts:=Filtered(GeneratorsOfGroup(G),g->not g in D);
    x:=First(lifts,g->true); y:=First(lifts,g->not g in ClosureGroup(D,x));
    if y=fail then y:=First(G,g->not g in ClosureGroup(D,x)); fi;
    lifts:=[x,y];
    DM:=CommutatorSubgroup(D,G);
    E:=ClosureGroup(ClosureGroup(PhiD,DM),[x^2,y^2,Comm(x,y)]);
    if E<>FrattiniSubgroup(G) then Add(fails,["L1 PhiM formula",IdGroup(G)]); fi;
    if RankPGroup(G)<>2+Lg(Index(D,E)) then Add(fails,["L2 dM formula",IdGroup(G)]); fi;
    # Lemma 3 centre fact
    if ForAll([x,y,x*y],g->ForAny(GeneratorsOfGroup(D),a->not Comm(a,g) in PhiD)) then
      stats.l3:=stats.l3+1;
      if not IsSubset(D,Centre(G)) then Add(fails,["L3 centre",IdGroup(G)]); fi;
    fi;
    inv:=[IdGroup(DerivedSubgroup(FrattiniSubgroup(G)))];
  else
    z:=First(G,g->not g^2 in D); lifts:=[z];
    Fz:=ClosureGroup(DerivedSubgroup(D),List(GeneratorsOfGroup(D),a->Comm(a,z)));
    if Fz<>DerivedSubgroup(G) then Add(fails,["L1 N' formula",IdGroup(G)]); fi;
    B:=ClosureGroup(PhiD,Fz);
    if ClosureGroup(B,z^2)<>FrattiniSubgroup(G) then Add(fails,["L1 PhiN formula",IdGroup(G)]); fi;
    if ClosureGroup(DerivedSubgroup(B),List(GeneratorsOfGroup(B),a->Comm(a,z^2)))<>DerivedSubgroup(FrattiniSubgroup(G)) then Add(fails,["L1 PhiN' formula",IdGroup(G)]); fi;
    if RankPGroup(G)<>1+Lg(Index(D,ClosureGroup(ClosureGroup(PhiD,Fz),z^4))) then Add(fails,["L2 dN formula",IdGroup(G)]); fi;
    # Lemma 2: involution in N\D => z^4 in Phi(D)<[[a,z],z]>
    if ForAny(Difference(AsList(G),AsList(D)),g->Order(g)=2) then
      if not z^4 in ClosureGroup(PhiD,List(GeneratorsOfGroup(D),a->Comm(Comm(a,z),z))) then Add(fails,["L2 dbar in X^2E",IdGroup(G)]); fi;
    fi;
    inv:=[IdGroup(DerivedSubgroup(G)),IdGroup(DerivedSubgroup(FrattiniSubgroup(G))),List(LowerCentralSeries(G),Size){[2..Length(LowerCentralSeries(G))]}];
  fi;
  auts:=List(lifts,g->Image(c.iso,GroupHomomorphismByImages(Ds,Ds,GeneratorsOfGroup(Ds),
        List(GeneratorsOfGroup(Ds),a->Image(f,PreImagesRepresentative(f,a)^g)))));
  Asub:=Group(Concatenation(c.inn,auts,[One(c.AP)]));
  found:=false;
  for r in c.reps do
    if r[1]=typ and Size(r[2])=Size(Asub) and IsConjugate(c.AP,r[2],Asub) then
      found:=true; stats.compared:=stats.compared+1;
      if r[3]<>inv then Add(fails,["L1 invariance",typ,id,IdGroup(G),r[4],r[3],inv]); fi;
      break;
    fi;
  od;
  if not found then Add(c.reps,[typ,Asub,inv,IdGroup(G)]); stats.classes:=stats.classes+1; fi;
  stats.ext:=stats.ext+1;
end;;
T1:=function(orders,cap1)
  local n,i,G,D,Q,typ;
  for n in orders do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>cap1 then Print("T1 LIMIT at ",[n,i]," ",stats,"\n"); return; fi;
      G:=SmallGroup(n,i); stats.ids:=stats.ids+1;
      for D in NormalSubgroups(G) do
        if Index(G,D)<>4 then continue; fi;
        Q:=AbelianInvariants(G/D);
        if Q=[2,2] then typ:="M"; elif Q=[4] then typ:="N"; else continue; fi;
        TestExt(G,D,typ);
      od;
    od;
    Print("T1 order ",n," done ",stats," fails ",Length(fails)," cpu ",Runtime()-start,"\n");
  od;
end;;
T1([16,32,64],120000);
T1([128],200000);
Print("T1 FAILS ",fails,"\n");

# ---------- T2: Lemma 2 and Lemma 4 on F1/F2 models with |D| in {4,8,16} (|P| = 64,128,256)
t2:=rec(D:=0,tuples:=0,built:=0,iso:=0,dEq:=0,invol:=0,l2fail:=0,l4:=0,l4ok:=0,l4fail:=0);;
Jgrp:=function()
  local C,a1,a2,q,S,T,Q8;
  Q8:=QuaternionGroup(IsPermGroup,8);
  C:=DirectProduct(CyclicGroup(IsPermGroup,4),CyclicGroup(IsPermGroup,4),Q8);
  q:=MinimalGeneratingSet(Q8);
  S:=Image(Embedding(C,1),MinimalGeneratingSet(CyclicGroup(IsPermGroup,4))[1])*Image(Embedding(C,3),q[1]);
  T:=Image(Embedding(C,2),MinimalGeneratingSet(Image(Embedding(C,2)))[1])^0;
  T:=Image(Embedding(C,2),GeneratorsOfGroup(Source(Embedding(C,2)))[1])*Image(Embedding(C,3),q[2]);
  return [Group(S,T),S,T];
end;;
JJ:=Jgrp();; Print("J order ",Size(JJ[1])," indep ",Size(Group(JJ[2]^2,JJ[3]^2,Comm(JJ[2],JJ[3]))),"\n");;
Build:=function(D,alpha,b,c,d,o,s3)
  # s3 = fail for standard construction, else [s0,s1,s2]
  local Q,gz,hom,S,e1,e2,zh,R,nat,P,emb,Jg;
  if s3=fail then
    Q:=DirectProduct(CyclicGroup(IsPermGroup,4*o),Group((1,2),(3,4)));
    gz:=[Image(Embedding(Q,1),GeneratorsOfGroup(Source(Embedding(Q,1)))[1]),Image(Embedding(Q,2),(1,2)),Image(Embedding(Q,2),(3,4))];
  else
    Q:=DirectProduct(CyclicGroup(IsPermGroup,4*o),JJ[1]);
    gz:=[Image(Embedding(Q,1),GeneratorsOfGroup(Source(Embedding(Q,1)))[1]),Image(Embedding(Q,2),JJ[2]),Image(Embedding(Q,2),JJ[3])];
  fi;
  e1:=IsomorphismPcGroup(Q); Q:=Image(e1); gz:=List(gz,g->Image(e1,g));
  hom:=GroupHomomorphismByImages(Q,AutomorphismGroup(D),gz,[alpha,b,c]);
  if hom=fail then return fail; fi;
  S:=SemidirectProduct(Q,hom,D); emb:=Embedding(S,2);
  zh:=List(gz,g->Image(Embedding(S,1),g));
  if s3=fail then R:=[zh[1]^4*Image(emb,d)^-1];
  else R:=[zh[1]^4*Image(emb,d)^-1,zh[2]^2*Image(emb,s3[1])^-1,zh[3]^2*Image(emb,s3[2])^-1,Comm(zh[2],zh[3])*Image(emb,s3[1]*s3[2]*s3[3])^-1];
  fi;
  R:=NormalClosure(S,Subgroup(S,R));
  nat:=NaturalHomomorphismByNormalSubgroup(S,R);
  P:=Image(nat,ClosureGroup(Image(emb,D),zh));
  return rec(P:=P,D:=Image(nat,Image(emb,D)),z:=Image(nat,zh[1]),b:=Image(nat,zh[2]),c:=Image(nat,zh[3]),
     emb:=CompositionMapping(nat,emb));
end;;
T2:=function(cap2)
  local n,i,D,A,iso,AP,cl,t,b,c,al,d,o,X,r,M0,N,PhiD,E,U,faith,inv,s,s3,psi,imgs,G3;
  for n in [4,8,16] do for i in [1..NumberSmallGroups(n)] do
    if Runtime()-start>cap2 then Print("T2 LIMIT ",[n,i]," ",t2,"\n"); return; fi;
    D:=SmallGroup(n,i); t2.D:=t2.D+1;
    A:=AutomorphismGroup(D); iso:=IsomorphismPermGroup(A); AP:=Image(iso);
    if Size(AP) mod 3<>0 then continue; fi;
    for cl in ConjugacyClasses(AP) do
      t:=Representative(cl); if Order(t)<>3 then continue; fi;
      for b in Filtered(AsList(AP),g->Order(g)=2) do
        c:=b^t; if Comm(b,c)<>One(AP) or c^t<>b*c then continue; fi;
        for al in Centralizer(AP,Group(b,t)) do
          if not PreImagesRepresentative(iso,al)^4 in InnerAutomorphismsAutomorphismGroup(A) then continue; fi;
          for d in D do
            if ConjugatorAutomorphism(D,d)<>PreImagesRepresentative(iso,al)^4 then continue; fi;
            if ForAny([al,b,t],g->Image(PreImagesRepresentative(iso,g),d)<>d) then continue; fi;
            o:=Order(d); t2.tuples:=t2.tuples+1;
            r:=Build(D,PreImagesRepresentative(iso,al),PreImagesRepresentative(iso,b),PreImagesRepresentative(iso,c),d,o,fail);
            if r=fail or Size(r.P)<>16*n then Print("BUILD FAIL ",[n,i],"\n"); continue; fi;
            t2.built:=t2.built+1;
            N:=ClosureGroup(r.D,r.z); M0:=ClosureGroup(r.D,[r.b*r.z^2,r.c]);
            PhiD:=FrattiniSubgroup(r.D);
            U:=ClosureGroup(PhiD,List(GeneratorsOfGroup(r.D),a->Comm(a,r.z)));
            faith:=ForAny(GeneratorsOfGroup(r.D),a->not Comm(a,r.b) in U);
            inv:=ForAny(Difference(AsList(N),AsList(r.D)),g->Order(g)=2);
            if inv then t2.invol:=t2.invol+1; fi;
            if RankPGroup(M0)=RankPGroup(N) and inv then t2.dEq:=t2.dEq+1;
              if not faith or Lg(Index(r.D,U))<3 then t2.l2fail:=t2.l2fail+1; Add(fails,["L2",[n,i]]); fi; fi;
            if IdGroup(M0)=IdGroup(N) then t2.iso:=t2.iso+1; fi;
            # Lemma 4 on every admissible s
            for s in Centre(D) do
              if Order(s)<>2 or ForAny([al,b,c],g->Image(PreImagesRepresentative(iso,g),s)<>s) then continue; fi;
              s3:=[s,Image(PreImagesRepresentative(iso,t),s),Image(PreImagesRepresentative(iso,t^2),s)];
              r:=Build(D,PreImagesRepresentative(iso,al),PreImagesRepresentative(iso,b),PreImagesRepresentative(iso,c),d,o,s3);
              t2.l4:=t2.l4+1;
              if r=fail or Size(r.P)<>16*n then t2.l4fail:=t2.l4fail+1; Add(fails,["L4 order",[n,i]]); continue; fi;
              imgs:=Concatenation([r.c,r.b*r.c,r.z],List(GeneratorsOfGroup(D),a->Image(r.emb,Image(PreImagesRepresentative(iso,t),a))));
              psi:=GroupHomomorphismByImages(r.P,r.P,Concatenation([r.b,r.c,r.z],List(GeneratorsOfGroup(D),a->Image(r.emb,a))),imgs);
              N:=ClosureGroup(r.D,r.z);
              G3:=List([r.b,r.c,r.b*r.c],g->ClosureGroup(N,g));
              if psi<>fail and IsBijective(psi) and Image(psi,G3[1])=G3[2] and Image(psi,G3[2])=G3[3]
                 and r.b^2=Image(r.emb,s3[1]) and r.c^2=Image(r.emb,s3[2]) and (r.b*r.c)^2=Image(r.emb,s3[3]) then t2.l4ok:=t2.l4ok+1;
              else t2.l4fail:=t2.l4fail+1; Add(fails,["L4 aut",[n,i]]); fi;
            od;
          od;
        od;
      od;
    od;
  od; Print("T2 order ",n," ",t2," cpu ",Runtime()-start,"\n"); od;
end;;
T2(cap);
Print("ALL FAILS ",fails,"\nVISITED T1 ids ",stats.ids," T2 D ids ",t2.D," cpu ",Runtime()-start,"\n");
QUIT;
