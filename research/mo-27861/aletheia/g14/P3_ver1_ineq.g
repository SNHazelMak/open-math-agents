# Verifier: inequality (1) of §1 and the action of Z(Aut P).
# For every noncyclic p-group P with p-group Aut (2-groups <= 64, 3-groups <= 729,
# plus census 2-groups of order 128/256 with |Aut|<=2|P| a 2-power), check
#  (i)  exp Z(A) <= min(exp(Z(P) cap Phi(P)), exp(P/P'))
#  (ii) Z(A) acts trivially on P/Phi(P) and on Omega_1(Z(P)).
SizeScreen([200,100]);;
Read("P3_ver1_list.g");
cnt:=[0,0];;
TestP:=function(P)
  local A,ZA,Z,F,U,e,g,a,O,x;
  if IsCyclic(P) then return; fi;
  A:=AutomorphismGroup(P);
  if not IsPGroup(A) or PrimePGroup(A)<>PrimePGroup(P) then return; fi;
  cnt[1]:=cnt[1]+1;
  ZA:=Centre(A);
  Z:=Centre(P); F:=FrattiniSubgroup(P);
  e:=Minimum(Exponent(Intersection(Z,F)),Maximum(AbelianInvariants(P)));
  if Exponent(ZA)>e then Print("INEQ1 FAIL ",IdGroup(P)," ",Exponent(ZA)," ",e,"\n"); fi;
  O:=Omega(Z,PrimePGroup(P),1);
  for a in GeneratorsOfGroup(ZA) do
    for g in GeneratorsOfGroup(P) do
      if not g^-1*Image(a,g) in F then Print("V FAIL ",IdGroup(P),"\n"); fi;
    od;
    for x in GeneratorsOfGroup(O) do
      if Image(a,x)<>x then Print("OMEGA FAIL ",IdGroup(P),"\n"); fi;
    od;
  od;
  if Exponent(ZA)=Exponent(Z) and Exponent(Z)>PrimePGroup(P) then cnt[2]:=cnt[2]+1; fi;
end;;
for k in [2..6] do for i in [1..NrSmallGroups(2^k)] do TestP(SmallGroup(2^k,i)); od; od;
Print("2-groups<=64 tested ",cnt,"\n");
for k in [2..6] do for i in [1..NrSmallGroups(3^k)] do TestP(SmallGroup(3^k,i)); od; od;
Print("plus 3-groups<=729 tested ",cnt,"\n");
for x in CensusList do TestP(SmallGroup(x[1],x[2])); od;
Print("plus census 128/256 tested ",cnt,"\n");
Print("DONE\n");
QUIT;
