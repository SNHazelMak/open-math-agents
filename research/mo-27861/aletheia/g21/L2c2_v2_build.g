Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();;
SizeScreen([2000,1000]);;
# Verifier V2: independent construction of presentation (2) from ALL u-invariant
# alternating forms (brute force), all delta; check order, isomorphism type count,
# gain formula (1); at |P|>=4096 check the Section 7 facts.
InvForms := function(k)
  local U, i, j, pairs, res, bits, B, t;
  U := NullMat(k,k,GF(2));
  for i in [1..k] do U[i][i]:=One(GF(2)); if i<k then U[i][i+1]:=One(GF(2)); fi; od; # row i = image of v_i
  pairs := Combinations([1..k],2);
  res := [];
  for bits in Tuples([0,1],Length(pairs)) do
    B := NullMat(k,k,GF(2));
    for t in [1..Length(pairs)] do
      if bits[t]=1 then B[pairs[t][1]][pairs[t][2]]:=One(GF(2)); B[pairs[t][2]][pairs[t][1]]:=One(GF(2)); fi;
    od;
    if U*B*TransposedMat(U)=B then Add(res,List(B,r->List(r,IntFFE))); fi;
  od;
  return res;
end;;

Build := function(D,k,B,delta)
  local F, g, x, y, z, rels, i, j, G, epi;
  F := FreeGroup(k+2);
  g := GeneratorsOfGroup(F); x := g[1]; y := g{[2..k+1]}; z := g[k+2];
  rels := [x^(2^D)/z, z^2, Comm(z,x), y[1]^2];
  for i in [1..k] do
    Add(rels, Comm(z,y[i]));
    for j in [i+1..k] do Add(rels, Comm(y[i],y[j])/z^B[i][j]); od;
    if i<k then Add(rels, y[i]^x/(y[i]*y[i+1])); else Add(rels, y[i]^x/(y[i]*z^delta)); fi;
  od;
  G := F/rels;
  epi := EpimorphismPGroup(G,2,D+4);
  return [Image(epi), Image(epi,G.1), Image(epi,G.2), List([2..k+1],i->Image(epi,G.(i))), Image(epi,G.(k+2))];
end;;

for Dk in [[6,5],[7,4],[8,3],[9,2]] do
  D := Dk[1]; k := Dk[2];
  forms := InvForms(k);
  Print("FORMS k=",k," count=",Length(forms)," ranks=",Collected(List(forms,b->RankMat(b*One(GF(2))))),"\n");
  groups := [];
  for B in forms do for delta in [0,1] do
    r := Build(D,k,B,delta);
    P := r[1];
    if Size(P)<>2^(D+k+1) then Error("order ",[D,k,B,delta]," ",Size(P)); fi;
    S := PCentralSeries(P,2);
    if Length(S)<>D+2 or Size(S[D+1])<>2 then Error("series"); fi;
    m := RankMat(B*One(GF(2)))/2;
    Add(groups,[P,m,delta,B,r]);
  od; od;
  # isomorphism classes
  classes := [];
  for t in groups do
    found := false;
    for c in classes do
      if c[2]=t[2] and IsomorphismGroups(c[1][1],t[1])<>fail then found:=true; break; fi;
    od;
    if not found then Add(classes,[t,t[2]]); fi;
  od;
  Print("TYPES D=",D," k=",k," : ",Length(classes)," expected ",Maximum(3,2*k-2),"\n");
  for c in classes do
    t := c[1]; P := t[1]; m := t[2];
    A := AutomorphismGroup(P);
    gain := LogInt(Size(A)/Size(P),2);
    f := k-1-Maximum(0,m-2); if 2*m=k then f:=f-1; fi;
    Ai := Image(IsomorphismPcGroup(A));
    Print("  m=",m," delta=",t[3]," gain=",gain," formula=",f," 2grp=",IsPGroup(A),
          " expZP=",Exponent(Centre(P))," expZA=",Exponent(Centre(Ai)),"\n");
    if gain<>f then Print("MISMATCH\n"); fi;
    if Size(P)>=4096 then
      x := t[5][2]; Y := t[5][4]; z := t[5][5];
      Nn := Group(Concatenation(Y,[z]));
      if Size(Nn)<>2^(k+1) then Error("N"); fi;
      ok5 := ForAll([0..31],rr->ForAll(Elements(Nn),n->(x^rr*n)^8=x^(8*rr)));
      ExpZ0 := Exponent(Centre(P));
      Print("   (5) holds: ",ok5,"  x^8 central: ",x^8 in Centre(P)," E=",ExpZ0," 2^(D-2)=",2^(D-2),"\n");
      if ExpZ0>2^(D-2) then
        Print("   exp(Z(A)^Phi(A))=",Exponent(Intersection(Centre(Ai),FrattiniSubgroup(Ai))),"\n");
      else
        iso := IsomorphismPcGroup(A);
        gam := GroupHomomorphismByImages(P,P,[x,Y[1]],[x^5,Y[1]]);
        gi := Image(iso,gam);
        ZA := Centre(Ai);
        pw := Group(List(GeneratorsOfGroup(ZA),w->w^(ExpZ0/2)));
        Om := Omega(Ai,2,LogInt(ExpZ0,2)-1);
        Print("   gamma^2 central: ",gi^2 in ZA," |gamma^2|=",Order(gi^2)," expZA=",Exponent(ZA),
              " |Z(A)^(E/2)|=",Size(pw)," <gamma,Omega_{E/2}>=A: ",Size(ClosureGroup(Om,gi))=Size(Ai),"\n");
      fi;
    fi;
  od;
od;
Print("V2 DONE\n");
QUIT_GAP(0);


