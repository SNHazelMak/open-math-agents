# Independent check of the portion of B outside the Part A graph.
C1Large := true;;
Read("C1v_ver2.g");
Read("../g10/C1_listb.g");

# For a primary decomposition of B count invertible endomorphisms.
AbAut := function(t)
  local x,p,i,val;
  val := Cost(t,t);
  for x in Collected(t) do
    p := SmallestRootInt(x[1]);
    for i in [1..x[2]] do val := val*(p^i-1)/p^i; od;
  od;
  return val;
end;;

CheckLarge := function(lo,hi)
  local nodes,n,i,a,K,Z,z,all,classes,stat,nd,A,fixed,iso,za,t,m,c,gens,d,q,L,sa,D,Q,idx;
  nodes := SortedList(Concatenation(LISTB,List([2..200],n -> [n,IdGroup(CyclicGroup(n))[2],Phi(n)])));
  stat := [0,0,0,0,0,0,0,0];
  for nd in nodes do
    n := nd[1]; i := nd[2]; a := nd[3];
    if n<lo or n>hi then continue; fi;
    K := SmallGroup(n,i); Z := Centre(K); z := AbelianInvariants(Z);
    all := Types(Z,QuoInt(2000,a));
    stat[1] := stat[1]+1; stat[2] := stat[2]+Length(all);
    classes := Filtered(all,t -> a*Cost(t,z)>511);
    stat[3] := stat[3]+Length(classes);
    classes := Filtered(classes,t -> n mod AbAut(t)=0);
    stat[4] := stat[4]+Length(classes);
    if stat[1] mod 200=0 then Print("through ",nd,": ",stat,"\n"); fi;
    if IsEmpty(classes) then continue; fi;
    A := AutomorphismGroup(K); iso := IsomorphismPermGroup(A);
    if Size(A)<>a then Error("census ",nd); fi;
    stat[5] := stat[5]+1;
    fixed := Filtered(AsList(Z),x -> ForAll(GeneratorsOfGroup(A),g -> Image(g,x)=x));
    za := Centre(Image(iso));
    if MaxP(Size(za))>MaxP(Size(Z)) then Error("centre prime ",nd); fi;
    for t in classes do
      m := a*Cost(t,z);
      c := Product(t,u -> Number(fixed,x -> IsOne(x^u)));
      d := Lcm(Concatenation([1],t));
      gens := GeneratorsOfGroup(Subgroup(Z,Filtered(AsList(Z),x -> IsOne(x^d))));
      if d=1 then q := Size(za);
      else
        q := Number(AsList(za),g -> ForAll(gens,x -> Image(PreImagesRepresentative(iso,g),x)=x));
      fi;
      if n mod (m/(q*c))<>0 then continue; fi;
      stat[6] := stat[6]+1;
      if MaxP(q*c)<>MaxP(Size(Z)) then continue; fi;
      stat[7] := stat[7]+1;
      if IsEmpty(t) then L := Image(iso); else L := Build(K,A,t); fi;
      if IsSolvableGroup(L) then L := Image(IsomorphismPcGroup(L)); fi;
      D := Centre(L);
      if Size(L)<>m or Size(D)<>q*c then Error("centre formula ",nd,t); fi;
      if IsAbelian(L) then
        sa := AbAut(AbelianInvariants(L));
      else
        Q := L/D;
        idx := Size(Q)*Cost(AbelianInvariants(Q),AbelianInvariants(D))/Size(Centre(Q));
        if n mod idx<>0 then continue; fi;
        sa := Size(AutomorphismGroup(L));
      fi;
      stat[8] := stat[8]+1;
      Print("tested ",[n,i]," ",t," ",m," ",c*q," ",sa,"\n");
      if n mod sa=0 then Error("possible return ",nd,t); fi;
    od;
  od;
  Print("DONE ",lo,"..",hi," ",stat,"\n");
end;;

if not IsBound(Lo) then Lo := 2; fi;
if not IsBound(Hi) then Hi := 200; fi;
CheckLarge(Lo,Hi);
QUIT;
