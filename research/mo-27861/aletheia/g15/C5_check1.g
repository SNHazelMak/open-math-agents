LoadPackage("autpgrp");;
PcAut := function(G)
  return Image(IsomorphismPcGroup(AutomorphismGroup(G)));
end;
C4Group := function(a)
  local A,T,U,x,y,q,th;
  A:=AbelianGroup(IsPcGroup,[2^a,2]); x:=A.1; y:=A.2; q:=2^(a-2);
  U:=AutomorphismGroup(A); th:=GroupHomomorphismByImages(A,A,[x,y],[x^(q+1)*y,x^(2*q)*y]);
  if th=fail or Order(th)<>2 then Error("bad C4 action"); fi;
  T:=CyclicGroup(IsPcGroup,2);
  return SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[th]),A);
end;
D8:=DihedralGroup(IsPcGroup,8); d8h:=PcAut(D8);
Print("CONTROL D8 |G|=",Size(D8)," |H1|=",Size(d8h)," iso=",IsomorphismGroups(d8h,D8)<>fail," id=",IdGroup(d8h),"\n");
ForFamily := function(a,b,checkC4)
  local A,U,T,reps,G0,r,h,j,R,hits,isoC4,H1,H2,G,q,expected;
  A:=AbelianGroup(IsPcGroup,[2^a,2^b]); U:=AutomorphismGroup(A); T:=CyclicGroup(IsPcGroup,2);
  reps:=Filtered(List(ConjugacyClasses(U),Representative),x->Order(x)<=2);
  G0:=C4Group(a); hits:=0;
  Print("F a=",a," b=",b," |G|=",2^(a+b+1)," actions=",Length(reps),"\n");
  for j in [1..Length(reps)] do
    h:=reps[j]; G:=SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[h]),A);
    R:=AutomorphismGroupPGroup(G);
    if R.size=Size(G) then
      hits:=hits+1; H1:=PcAut(G); H2:=PcAut(H1);
      isoC4:=checkC4 and b=1 and IsomorphismGroups(G,G0)<>fail;
      Print(" HIT j=",j," c4=",isoC4," clG=",NilpotencyClassOfGroup(G)," |H1|=",Size(H1)," clH1=",NilpotencyClassOfGroup(H1)," isoG=",IsomorphismGroups(H1,G)<>fail," |H2|=",Size(H2)," p2=",IsPGroup(H2),"\n");
    fi;
  od;
  Print(" SUMMARY a=",a," b=",b," hits=",hits,"\n");
end;
for a in [7..10] do ForFamily(a,1,true); od;
for a in [6..9] do ForFamily(a,2,false); od;
for a in [5..8] do ForFamily(a,3,false); od;
P4:=C4Group(4); HP4:=PcAut(P4);
Print("CONTROL P4 H1id=",IdGroup(HP4)," H1expected=",IdGroup(DirectProduct(D8,AbelianGroup(IsPcGroup,[4,2])))," |H2|=",Size(PcAut(HP4)),"\n");
Print("DONE\n");
QUIT;

