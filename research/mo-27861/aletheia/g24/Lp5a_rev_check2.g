# Lp5a_rev check2: the product E'C of (E)/(F).
# For each class of maximum elementary abelian E <= P/Z(P): build E'C in a pc
# image of the actual Aut(P), check |E'C| = p^b exactly, compute its
# centralizer, decide maximality (#p-torsion = |E'C|), the largest elementary
# extension a(C_Aut(E'C)), and verify Proposition (E) on every p-element of
# the centralizer (trivial on V=P/Phi and on S, moves T only by Z(P)).
Read("../screenlib.g");; ScreenSelfTest();; Read("Lp5a_lib.g");;
ProdCheck:=function(n,i)
  local P,p,D,a,A,iso,Y,S,F,ZP,gx,C,ps,y,g,k,q,Q,sub,E,T,I,B,cen,tors,b,res,x,al,aY,ext,maxi;
  P:=SmallGroup(n,i); p:=PrimePGroup(P); D:=Lp5aData(P);
  if D.s<>0 then ScreenFail("s<>0"); fi;
  S:=Omega(Centre(P),p,1); F:=FrattiniSubgroup(P); ZP:=Centre(P);
  a:=EaRank(P,p,infinity); b:=D.aI+D.d*D.r-D.rI;
  A:=AutomorphismGroup(P); iso:=IsomorphismPcGroup(A); Y:=Image(iso);
  if not IsPGroup(Y) then ScreenFail("Aut not p-group"); fi;
  aY:=EaRank(Y,p,infinity);
  gx:=MinimalGeneratingSet(P); C:=TrivialSubgroup(Y);
  for k in [1..Length(gx)] do
    for g in GeneratorsOfGroup(S) do
      ps:=ShallowCopy(gx); ps[k]:=ps[k]*g;
      C:=ClosureGroup(C,Image(iso,GroupHomomorphismByImages(P,P,gx,ps)));
    od;
  od;
  if not (IsElementaryAbelian(C) and Size(C)=p^(D.d*D.r)) then ScreenFail("shift group"); fi;
  Print("case ",[n,i]," class ",NilpotencyClassOfGroup(P)," |Z|=",Size(ZP),
        " [d,r,s,a,aI,rI,delta,rho,zc] ",[D.d,D.r,D.s,a,D.aI,D.rI,D.aI-a+D.r,D.rho,D.zc],
        " b=",b," a(Aut)=",aY," |Aut|=",Size(Y),"\n");
  q:=NaturalHomomorphismByNormalSubgroup(P,ZP); Q:=Image(q);
  sub:=List(ConjugacyClassesSubgroups(LatticeByCyclicExtension(Q,IsElementaryAbelian)),Representative);
  res:=[];
  for E in Filtered(sub,G->Size(G)=p^D.aI) do
    T:=PreImage(q,E);
    I:=Subgroup(Y,List(GeneratorsOfGroup(T),x->Image(iso,InnerAutomorphism(P,x))));
    B:=ClosureGroup(C,I);
    if not (IsElementaryAbelian(B) and Size(B)=p^b) then ScreenFail("product dimension <> b"); fi;
    cen:=Centralizer(Y,B);
    tors:=Number(AsList(cen),x->x^p=One(Y));
    for x in AsList(cen) do
      al:=PreImagesRepresentative(iso,x);
      if not ForAll(GeneratorsOfGroup(P),g->g^-1*Image(al,g) in F) then ScreenFail("(E) on V"); fi;
      if not ForAll(GeneratorsOfGroup(S),g->Image(al,g)=g) then ScreenFail("(E) on S"); fi;
      if not ForAll(GeneratorsOfGroup(T),g->g^-1*Image(al,g) in ZP) then ScreenFail("(E) on T"); fi;
    od;
    maxi:=(tors=Size(B));
    ext:=EaRank(cen,p,infinity);
    Print("  E-preimage ",StructureDescription(T)," |E'C|=",Size(B)," |Cent|=",Size(cen),
          " #p-torsion=",tors," maximal=",maxi," a(Cent)=",ext,"\n");
    Add(res,[maxi,ext]);
  od;
  return rec(a:=a,b:=b,aY:=aY,res:=res);
end;;
r:=ProdCheck(64,32);;
if not (r.a=4 and r.b=4 and r.aY=5 and [true,4] in r.res and ForAny(r.res,x->x[2]=5)) then ScreenFail("64#32"); fi;
Print("64#32: strict growth, but one choice of E'C is a maximal (non-maximum) elementary subgroup\n");
r:=ProdCheck(128,52);;
if not (r.a=4 and r.b=4 and r.aY=5 and [true,4] in r.res) then ScreenFail("128#52"); fi;
Print("128#52: same phenomenon with |Z|=4\n");
r:=ProdCheck(128,117);;
if not (r.a=3 and r.b=2 and r.aY=5) then ScreenFail("128#117"); fi;
Print("128#117: b=2 < a=3; strictness via E'C needs a-b+1=2 new directions; a(Cent) per choice ",List(r.res,x->x[2]),"\n");
# C2: the unqualified bound a(Aut) >= a(P/Z)+d*r-r(P/Z) fails (s=1); (A) with (d-s)r holds.
P:=CyclicGroup(2);; F:=FrattiniSubgroup(P);; S:=Omega(Centre(P),2,1);;
cd:=LogInt(Index(P,F),2);; cr:=LogInt(Size(S),2);; cs:=LogInt(Index(ClosureGroup(F,S),F),2);;
# P/Z(P) is trivial, so a(P/Z)=r(P/Z)=0.
Print("C2 [d,r,s,|P/Z|,|Aut|] ",[cd,cr,cs,Index(P,Centre(P)),Size(AutSucc(P))],"\n");
if not (cd=1 and cr=1 and cs=1 and Index(P,Centre(P))=1 and Size(AutSucc(P))=1) then ScreenFail("C2"); fi;
Print("C2: unqualified d*r bound would give 1 > a(Aut)=0; (A) with (d-s)r gives 0\n");
ScreenPass();
