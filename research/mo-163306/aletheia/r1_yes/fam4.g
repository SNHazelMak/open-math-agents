# Family F4: Case-2 symmetrisation by a twisted triple fibre product over Q = P0/D0 = C4 x C2^2.
# Input: P0 with N0 (P0/N0 = C2^2) and a C4-kernel M0 with |P0 : M0 cap N0| = 16, D0 = M0 cap N0.
# s in Aut(Q): x -> x, y1 -> y2, y2 -> y1 y2 (x generates N0/D0, y1,y2 generate M0/D0).
#   P = { (p1,p2,p3) : rho(p2) = s rho(p1), rho(p3) = s^2 rho(p1) },  |P| = |D0|^3 * 16.
# The shift (p1,p2,p3) -> (p2,p3,p1) is an automorphism of P that fixes N = rho^-1<x> (diagonal) and
# induces s on P/D0^3 = Q, so it permutes the three G's: G1 ~= G2 ~= G3 automatically.
Read(Concatenation(F4Dir, "/fam3.g"));;

F4Build := function(P0, N0, M0)
  local D0, rho, Q, xq, yq, sv, D3, e, lift, gens, P, N, M, d, iso, q, imgsQ, sQ, ex, xs;
  D0 := Intersection(M0, N0);
  rho := NaturalHomomorphismByNormalSubgroup(P0, D0);
  Q := Image(rho);
  xq := First(Image(rho, N0), z -> Order(z) = 4);
  yq := MinimalGeneratingSet(Image(rho, M0));
  if Length(yq) <> 2 then return fail; fi;
  sQ := GroupHomomorphismByImages(Q, Q, [xq, yq[1], yq[2]], [xq, yq[2], yq[1]*yq[2]]);
  if sQ = fail or not IsBijective(sQ) then return fail; fi;
  D3 := DirectProduct(P0, P0, P0);
  e := List([1..3], i -> Embedding(D3, i));
  lift := z -> PreImagesRepresentative(rho, z);
  gens := [];
  for d in GeneratorsOfGroup(D0) do Append(gens, List(e, f -> Image(f, d))); od;
  for q in [xq, yq[1], yq[2]] do
    Add(gens, Image(e[1], lift(q)) * Image(e[2], lift(Image(sQ, q))) * Image(e[3], lift(Image(sQ, Image(sQ, q)))));
  od;
  P := Subgroup(D3, gens);
  q := xq;
  xs := Image(e[1], lift(q)) * Image(e[2], lift(q)) * Image(e[3], lift(q));
  N := ClosureGroup(Subgroup(D3, Filtered(gens, g -> true){[1..3*Length(GeneratorsOfGroup(D0))]}), xs);
  iso := IsomorphismPcGroup(P);
  return [Image(iso), Image(iso, N)];
end;;

F4Cases := function(P0)
  local res, Ns, N0, Ms, M0;
  res := [];
  if Length(AbelianInvariants(P0)) < 3 then return res; fi;
  Ns := Filtered(NormalSubgroups(P0), X -> Index(P0, X) = 4 and IsSubset(X, FrattiniSubgroup(P0))
                 and IsElementaryAbelian(P0 / X));
  Ms := F3Kernels(P0);
  for N0 in Ns do
    for M0 in Ms do
      if Index(P0, Intersection(M0, N0)) = 16 then Add(res, [N0, M0]); fi;
    od;
  od;
  return res;
end;;

F4Run := function(ord, ids, onlyIso)
  local id, P0, cs, c, b, r, hits, cnt;
  hits := []; cnt := 0;
  for id in ids do
    P0 := SmallGroup(ord, id);
    cs := F4Cases(P0);
    for c in cs do
      if (not onlyIso) or IdGroup(c[1]) = IdGroup(c[2]) then
        b := F4Build(P0, c[1], c[2]);
        if b <> fail and Index(b[1], b[2]) = 4 and not IsAbelian(b[1]) then
          cnt := cnt + 1;
          r := F3Test(b[1], b[2]);
          if r[3] > 0 then
            Print("P0=", [ord, id], " N0=", IdGroup(c[1]), " M0=", IdGroup(c[2]), " |P|=", Size(b[1]),
                  " res=", r, "\n");
          fi;
          if r[4] > 0 then Print("HIT\n"); Add(hits, [ord, id, c]); fi;
        fi;
      fi;
    od;
  od;
  Print("done ", ord, " ", ids[1], "..", ids[Length(ids)], " tested=", cnt, " hits=", Length(hits), "\n");
  return hits;
end;;
