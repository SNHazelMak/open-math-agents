# E7: SG(128,696) -- do isomorphisms between isomorphic overgroups carry the marked C4-kernel H_v to H_w?
Read("cosci/c1/test2/lib.g");;
P := SmallGroup(128, 696);;
cnt := 0;;
for mk in Case2Marks(P) do
  M := mk[1]; N := mk[2]; G := mk[3];
  if IsAbelian(N) or IdGroup(M) <> IdGroup(N) then continue; fi;
  idG := List(G, IdGroup); H := List(G, g -> Intersection(g, M));
  pr := First(Combinations([1..3], 2), c -> idG[c[1]] = idG[c[2]]);
  if pr = fail then continue; fi;
  cnt := cnt + 1; if cnt > 2 then break; fi;
  v := pr[1]; w := pr[2];
  iso := IsomorphismGroups(G[v], G[w]);
  A := AutomorphismGroup(G[w]);
  imgs := Set(List(AsList(A), a -> IdGroup(Image(a, Image(iso, H[v])))));
  Print("G ids ", idG, " H ids ", List(H, IdGroup), " pair ", pr, "\n");
  Print("  types of alpha(psi(H_v)) over all isomorphisms psi: ", imgs, "   H_w type ", IdGroup(H[w]), "\n");
  Print("  marked tau: v ", TrT(G[v], H[v]), "  w ", TrT(G[w], H[w]), "\n");
  # does some isomorphism G_v -> G_w map N to N?
  Print("  some iso maps N to N: ", ForAny(AsList(A), a -> Image(a, Image(iso, N)) = N),
        "; some iso maps (N,H_v) to (N,H_w): ", ForAny(AsList(A), a -> Image(a, Image(iso, N)) = N and Image(a, Image(iso, H[v])) = H[w]), "\n");
  invN := IdGroup(N);
  As := Filtered(MaximalSubgroups(G[w]), B -> IdGroup(B) = invN);
  mx := List(As, B -> Set(MaximalSubgroups(B), IdGroup));
  S := Filtered(EvKernelsToC4(G[w]), L -> ForAny([1..Length(As)], k -> not IsSubset(As[k], L) and IdGroup(L) in mx[k]));
  Print("  S(G_w) types with transfer: ", Collected(List(S, L -> [IdGroup(L), TrT(G[w], L)])), "\n");
od;
Print("DONE\n");
QUIT;
