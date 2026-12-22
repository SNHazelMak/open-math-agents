# E4: near-miss candidates. Global: cand (path of a .g defining Candidate()). Run from mo-163306.
Read("cosci/c1/test2/lib.g");;
Read(cand);;
P := Candidate();; if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
Ty := function(H) if Size(H) <= 256 then return IdGroup(H); fi; return EvInv(H); end;;
Print("cand ", cand, " |P|=", Size(P), "\n");
for mk in Case2Marks(P) do
  M := mk[1]; N := mk[2]; G := mk[3];
  if IsAbelian(N) or EvInv(M) <> EvInv(N) then continue; fi;
  if not EvIso(M, N) then continue; fi;
  H := List(G, g -> Intersection(g, M));
  Print("marking: Gab=", List(G, AbelianInvariants), " Hv types=", List(H, h -> Ty(h){[1..Minimum(2,Length(Ty(h)))]}), "\n");
  Print("  Hv pairwise iso: ", [EvIso(H[1],H[2]), EvIso(H[1],H[3]), EvIso(H[2],H[3])], "\n");
  Print("  marked tau_v = ", List([1..3], v -> TrT(G[v], H[v])), "\n");
  Print("  T4 distinct count = ", Length(Set(G, T4)), "\n");
  invN := EvInv(N);
  for v in [1..3] do
    As := Filtered(MaximalSubgroups(G[v]), A -> EvInv(A) = invN);
    mx := List(As, A -> Set(MaximalSubgroups(A), Ty));
    S := Filtered(EvKernelsToC4(G[v]), L -> ForAny([1..Length(As)], k -> not IsSubset(As[k], L) and Ty(L) in mx[k]));
    tl := List(S, L -> [TrT(G[v], L), Ty(L)]);
    Print("  v=", v, " #A~N(inv)=", Length(As), " |S|=", Length(S), " types=", Length(Set(tl, x -> x[2])),
          " Hv in S types=", Ty(H[v]) in Set(tl, x -> x[2]),
          " tauPinned=", ForAll(Set(tl, x -> x[1]), tau -> Length(Set(Filtered(tl, x -> x[1] = tau), x -> x[2])) = 1), "\n");
  od;
od;
Print("DONE\n");
QUIT;
