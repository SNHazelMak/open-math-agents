# P2_check1.g -- run in g13.  Uses the |Aut| census of ../../search/out (all groups of order <= 511).
# For every noncyclic nonabelian p-group P (p = 2: |P| <= 256; p = 3: |P| <= 243) with
# |Aut P| <= |P| (equivalently |Out P| <= |Z(P)|), recompute Aut P and test:
#   (b) hypothesis H2 => |Hom(P/ZP',Z)| < |Z||Z2:Z|  and X = Hom(P/ZP',Z) explicit;
#   (c) Omega1(Z) <= FrG, d r > n, H2 => log|B1:Z| >= d r - n + 1;
#   (d) Z cyclic => |Z2:Z| = |P:C_P(Z2)|;
#   (a) the local extremal conditions LE fail for every such P (so no member of order <= 256 / 243
#       can be the extremal member, consistent with the exhaustive census), and record which
#       condition fails.
SizeScreen([220,100]);;
Print("GAP ",GAPInfo.Version,"\n");
Census := function(n)
  local l, lo, f, k, x;
  l := [];
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f := InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for k in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      x := SplitString(ReadLine(f)," \n");
      if Int(x[1])<>n or Int(x[2])<>k or not x[3] in ["cyc","ok","big"] then Error("census"); fi;
      if x[3]="cyc" then Add(l,0); else Add(l,Int(x[4])); fi;
    od;
    CloseStream(f);
  od;
  return l;
end;;
HomSize := function(l1, l2) local a, b, s; s := 1;
  for a in l1 do for b in l2 do s := s*Gcd(a,b); od; od; return s; end;;
bad := 0;;
for p in [2,3] do
  for k in [3..LogInt(511,p)] do
    n := p^k; l := Census(n);
    for i in [1..NrSmallGroups(n)] do
      if l[i] = 0 or l[i] > n then continue; fi;
      G := SmallGroup(n,i);
      if IsAbelian(G) then
        Print([n,i]," abelian ",AbelianInvariants(G)," |Aut|=",l[i],"\n"); continue;
      fi;
      A := AutomorphismGroup(G);
      if Size(A) <> l[i] then Error("census mismatch"); fi;
      CZ := Centre(G); h := NaturalHomomorphismByNormalSubgroup(G,CZ);
      Z2 := PreImage(h, Centre(Image(h)));
      W := AbelianInvariants(FactorGroup(G, ClosureGroup(CZ, DerivedSubgroup(G))));
      hom := HomSize(W, AbelianInvariants(CZ)); u := Size(Z2)/Size(CZ);
      ZA := Centre(A);
      H2 := Size(A) < n or Size(ZA) <= Size(CZ);
      pA := Size(A) = p^LogInt(Size(A),p);
      FrG := FrattiniSubgroup(G); R := Omega(CZ,p,1);
      r := Length(AbelianInvariants(CZ)); nn := LogInt(Size(CZ),p);
      dd := Length(AbelianInvariants(G/FrG));
      # local extremal conditions
      why := [];
      if not pA then Add(why,"Aut not p-group"); fi;
      if IdGroup(G) = [8,3] then Add(why,"P=D8"); fi;
      if pA and Size(A) = n then
        if Size(ZA) > Size(CZ) then Add(why,"|Z(A)|>|Z|"); fi;
        AA := Size(AutomorphismGroup(Image(IsomorphismPermGroup(A))));
        if AA > n then Add(why,Concatenation("|Aut A|=",String(AA),">|P|")); fi;
        if Size(A) = 8 and IdGroup(A) = [8,3] then Add(why,"A=D8"); fi;
      fi;
      line := Concatenation(String([n,i])," |A|=",String(Size(A))," cl=",
        String(NilpotencyClassOfGroup(G))," Z=",String(AbelianInvariants(CZ)),
        " |Z(A)|=",String(Size(ZA))," W=",String(W)," hom=",String(hom)," u=",String(u),
        " H2=",String(H2));
      if H2 then
        if not hom < Size(CZ)*u then bad := bad+1; Append(line," FAIL(b)"); fi;
        if IsSubgroup(FrG,R) and dd*r > nn then
          B1 := Filtered(AsList(Z2), b -> ForAll(GeneratorsOfGroup(G), x -> Comm(x,b) in R));
          u1 := LogInt(Length(B1)/Size(CZ),p);
          Append(line,Concatenation(" (c):u1=",String(u1),">=",String(dd*r-nn+1)));
          if u1 < dd*r-nn+1 then bad := bad+1; Append(line," FAIL(c)"); fi;
        fi;
      fi;
      if IsCyclic(CZ) then
        if u <> Index(G, Centralizer(G,Z2)) then bad := bad+1; Append(line," FAIL(d)"); fi;
      fi;
      if why = [] then bad := bad+1; Append(line," LE HOLDS (unexpected)");
      else Append(line,Concatenation(" LE fails: ",JoinStringsWithSeparator(why,"; "))); fi;
      Print(line,"\n");
    od;
  od;
od;
Print("bad = ",bad,"\n");
QUIT;
