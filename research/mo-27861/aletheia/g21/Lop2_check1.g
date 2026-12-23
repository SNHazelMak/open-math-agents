Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([250,10000]);
Lop2scan:=function(p,n,lo,hi)
 local i,G,A,a,h,k,c,e,z,w,v,s,t,r,m,j,ct,pc,phi,D,E,b,F;
 ct:=0; pc:=0; r:=0;
 for i in [lo..hi] do
  G:=SmallGroup(p^n,i);
  if IsAbelian(G) then continue; fi;
  if not IsSubgroup(FrattiniSubgroup(G),Omega(Centre(G),p)) then continue; fi;
  if IsBound(Lop2skipCyclic) and NilpotencyClassOfGroup(G)=2 and IsCyclic(Centre(G)) then
   Print("CLASS TWO CYCLIC ",[p^n,i],"\n");
   continue;
  fi;
  A:=AutomorphismGroup(G);
  if not IsPGroup(A) or Size(A) mod p<>0 then continue; fi;
  ct:=ct+1;
  a:=Image(IsomorphismPcGroup(A));
  c:=NilpotencyClassOfGroup(a);
  if c<=2 or NilpotencyClassOfGroup(G)<=2 then
   z:=Centre(G); w:=Centre(a); D:=DerivedSubgroup(a); phi:=FrattiniSubgroup(a);
   v:=FrattiniSubgroup(G); s:=Omega(z,p);
   b:=ForAll(GeneratorsOfGroup(A),f->ForAll(GeneratorsOfGroup(G),x->x^-1*Image(f,x) in v));
   F:=ForAll(GeneratorsOfGroup(A),f->ForAll(GeneratorsOfGroup(s),x->Image(f,x)=x));
   if c<=2 then
    pc:=pc+1;
    if not (b or F) or NilpotencyClassOfGroup(G)>3 then Error("quadratic action"); fi;
   fi;
   E:=Exponent(w)=Exponent(z) and Exponent(Intersection(w,phi))=Exponent(z) and Exponent(a/D)>=Exponent(z) and IsSubgroup(phi,Omega(w,p));
   if E then r:=r+1; fi;
   Print("CASE ",p^n," ",i," ",NilpotencyClassOfGroup(G),"->",c," ",AbelianInvariants(z)," ",AbelianInvariants(G)," ",AbelianInvariants(w)," ",AbelianInvariants(a)," ",AbelianInvariants(D)," ",b," ",F," ",E,"\n");
  fi;
 od;
 Print("TOTAL ",[p,n,lo,hi]," pAut=",ct," lowAut=",pc," candidate=",r," runtime=",Runtime(),"\n");
end;
if not IsBound(Lop2bounds) then
 for j in [1..5] do Lop2scan(5,j,1,NrSmallGroups(5^j)); od;
 for j in [1..6] do Lop2scan(3,j,1,NrSmallGroups(3^j)); od;
else
 for j in [0..QuoInt(Lop2bounds[2]-Lop2bounds[1],250)] do
  Lop2scan(3,7,Lop2bounds[1]+250*j,Minimum(Lop2bounds[1]+250*j+249,Lop2bounds[2]));
 od;
fi;
Print("COMPLETE\n");
QUIT_GAP(0);
