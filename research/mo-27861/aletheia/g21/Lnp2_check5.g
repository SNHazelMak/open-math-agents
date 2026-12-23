Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([180,100]);;

# A second exhaustive periodic-candidate screen. Enumerate the fixed
# subgroup first, and then the pointwise stabilizer inside Aut(N).
LnpFixed:=function(p,h)
  local N,Z,n,i,c,F,U,A,z,B,V,I;
  c:=[0,0,0,0,0,0,0];
  for n in [0..h] do
    for i in [1..NrSmallGroups(p^n)] do
      c[1]:=c[1]+1;
      N:=SmallGroup(p^n,i); Z:=Centre(N);
      if Exponent(Z)<=p then continue; fi;
      c[2]:=c[2]+1;
      if Index(N,Z)<p^3 then continue; fi;
      c[3]:=c[3]+1;
      if Index(N,Z)<>p^3 then Error("unexpected larger index"); fi;
      for F in MaximalSubgroups(N) do
        if not IsSubgroup(F,Z) then continue; fi;
        c[4]:=c[4]+1;
        if not IsSubgroup(F,Centralizer(N,F)) then continue; fi;
        c[5]:=c[5]+1;
        A:=AutomorphismGroup(N); B:=A;
        for z in GeneratorsOfGroup(F) do
          B:=Stabilizer(B,z,function(x,g) return Image(g,x); end);
        od;
        I:=Subgroup(A,List(GeneratorsOfGroup(N),x->ConjugatorAutomorphism(N,x)));
        if Index(B,Intersection(I,B)) mod p^2<>0 then continue; fi;
        c[6]:=c[6]+1;
        for V in ConjugacyClassesSubgroups(B) do
          U:=Representative(V);
          if Size(U)=p^2 and Exponent(U)=p and Size(Intersection(U,I))=1 then
            c[7]:=c[7]+1;
            Print("candidate ",[p,n,i,Size(F),Size(U)],"\n");
          fi;
        od;
      od;
    od;
  od;
  Print("kernel orders <= ",p^h," ",c,"\n");
  return c[7];
end;;
LnpBases:=function(p,e)
  local k,i,Q,hits;
  for k in [3,4] do
    hits:=LnpFixed(p,e-k);
    for i in [1..NrSmallGroups(p^k)] do
      Q:=SmallGroup(p^k,i); if IsAbelian(Q) then continue; fi;
      if NilpotencyClassOfGroup(Q)=2 then
        if AbelianInvariants(Q/Centre(Q))<>[p,p] or hits>0 then Error("unresolved action"); fi;
        Print("base ",IdGroup(Q)," class two excluded\n");
      else
        if p^(e-k)>=p^(2*RankPGroup(Q)^2+1) then Error("N3"); fi;
        Print("base ",IdGroup(Q)," class three excluded by N3\n");
      fi;
    od;
  od;
end;;
Print("[kernels, long centre, index, maximal F, centralizer test, eligible stabilizers, actions]\n");
LnpBases(2,8);
LnpBases(3,6);
Print("Lnp2 CHECK5 PASS\n");
QUIT_GAP(0);
