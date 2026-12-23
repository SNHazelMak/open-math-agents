SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
F := FreeGroup("x","y","w","z");; x:=F.1;; y:=F.2;; w:=F.3;; z:=F.4;;
Cheap := X -> [AbelianInvariants(X), RankPGroup(X), Size(DerivedSubgroup(X)), NilpotencyClassOfGroup(X)];;
for e in [1, 0] do
 U := F/[Comm(x,y)*z^-4, Comm(x,w)*z^(-4*e), Comm(y,w), Comm(z,x), Comm(z,y), Comm(z,w)];;
 for c in [2..8] do
  q := PQuotient(U, 2, c);; ep := EpimorphismQuotientSystem(q);; P := Image(ep);;
  Print("e=", e, " class ", c, " |P|=2^", Log(Size(P),2), " nilclass ", NilpotencyClassOfGroup(P), "\n");
  if Size(P) >= 2^12 then break; fi;
 od;
 if Size(P) > 2^14 then continue; fi;
 zi := Image(ep, U.4);; Print("  z central: ", zi in Centre(P), " order ", Order(zi), " class(P)=", NilpotencyClassOfGroup(P), "\n");
 tr := EvTriples(P);; Ms := EvKernelsToC4(P);;
 Print("  #N ", Length(tr[2]), " #M ", Length(Ms), "\n");
 tot := 0;; z4 := 0;; pass := 0;; best := [];;
 for t in tr[2] do
  N := t[1]; Gs := tr[1]{t[2]};
  gi := List(Gs, Cheap);
  for M in Ms do
   if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
   tot := tot + 1;
   D := Intersection(M, N);
   if not (zi^2 in D) then
     z4 := z4 + 1;
     if Cheap(M) = Cheap(N) and gi[1] = gi[2] and gi[2] = gi[3] and DerivedSubgroup(M) <> DerivedSubgroup(N) then
       pass := pass + 1; if Length(best) < 3 then Add(best, [Cheap(N), gi[1]]); fi;
     fi;
   fi;
  od;
 od;
 Print("  Case-2 pairs ", tot, " with z order 4 mod D ", z4, " passing cheap filter ", pass, " ", best, "\n");
od;
QUIT;
