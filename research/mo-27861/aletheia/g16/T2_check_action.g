# Independently compute the simultaneous action on V and S by permutations.
SizeScreen([180,40]);;
T2Stats:=[0,0,0,0];;
T2Actions:=function(P)
  local Z,S,F,A,hom,Q,ql,sl,perm,acts,H,pc,B,I,T,g,om,t,gs,fix,corr,d,basis;
  Z:=Centre(P); om:=SortedList(AbelianInvariants(Z));
  if Length(om)<>2 or om[1]>=om[2] then return; fi;
  F:=FrattiniSubgroup(P); S:=Omega(Z,2,1);
  if not IsSubgroup(F,Z) then return; fi;
  if not ForAny(Elements(S),s->s<>One(P) and s in DerivedSubgroup(P)
     and not s in Agemo(Z,2,LogInt(om[2],2)-1)) then return; fi;
  A:=AutomorphismGroup(P);
  if Size(A)<>2^LogInt(Size(A),2) then return; fi;
  hom:=NaturalHomomorphismByNormalSubgroup(P,F); Q:=Image(hom);
  ql:=Elements(Q); sl:=Elements(S);
  perm:=a->PermList(Concatenation(
      List(ql,x->Position(ql,Image(hom,Image(a,PreImagesRepresentative(hom,x))))),
      List(sl,x->Length(ql)+Position(sl,Image(a,x)))));
  acts:=List(GeneratorsOfGroup(A),perm); H:=Group(acts);
  pc:=IsomorphismPcGroup(A); B:=Image(pc);
  I:=Image(pc,InnerAutomorphismsAutomorphismGroup(A));
  T:=Centralizer(B,I); g:=Index(B,ClosureGroup(T,I));
  if not ForAll(GeneratorsOfGroup(T),x->IsOne(perm(PreImagesRepresentative(pc,x))))
     or g mod Size(H)<>0 then Error("central action"); fi;
  # Enumerate all maps V -> S, not just generators of the fixed subgroup.
  gs:=MinimalGeneratingSet(Q); d:=Length(gs);
  fix:=0;
  for basis in Tuples(sl,d) do
    corr:=GroupHomomorphismByImages(Q,S,gs,basis);
    if ForAll(GeneratorsOfGroup(A),a->ForAll(gs,
           x->Image(corr,Image(hom,Image(a,PreImagesRepresentative(hom,x))))=Image(a,Image(corr,x))))
       then fix:=fix+1; fi;
  od;
  t:=LogInt(fix,2);
  if Size(H)*t<2*d then Error("fixed multiplicity"); fi;
  T2Stats[1]:=T2Stats[1]+1;
  if Size(H)>1 then T2Stats[2]:=T2Stats[2]+1; fi;
  if g=Size(H) then T2Stats[3]:=T2Stats[3]+1; fi;
  if ForAny(acts,a->ForAny([1..4],j->(Length(ql)+j)^a<>Length(ql)+j)) then
    if g<2 then Error("missing extra index"); fi;
    T2Stats[4]:=T2Stats[4]+1;
  fi;
end;;
for n in [32,64,128] do
  for i in [1..NrSmallGroups(n)] do T2Actions(SmallGroup(n,i)); od;
  Print("through ",n," [tested, nontrivial H, index equality, moved socle] = ",T2Stats,"\n");
od;
if Minimum(T2Stats)=0 then Error("insufficient controls"); fi;
Print("T2 ACTION CHECK PASS\n");
QUIT;
