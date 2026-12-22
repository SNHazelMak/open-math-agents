# C1_search.g : twisted searches for claim C1.  Set PART ("A" or "B"), WK, NW, OUTF before reading.
#  Part A: twisted Aut-graph on all groups of order <= 511: every edge K --T--> F_T(K) with |F_T(K)| <= 511,
#          for every K with Z(K) != 1 and |Aut K| <= 511 and every twist class T (mod exp Z(K)).
#          Line:  E kn ki T w idn idi |Z(F)|
#  Part B: twisted 2-cycles K --B--> L --A--> K with |K| <= 200, |L| <= 2000, all twist classes A, B.
#          Lines: P (pair passed the Inn/divisibility filters, Aut L computed), HIT (F_A(L) = K), D (K done).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/C1_lib.g");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/C1_lista.g");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/C1_listb.g");

S2 := x -> ReplacedString(String(x), " ", "");
Wr := function(arg) AppendTo(OUTF, JoinStringsWithSeparator(List(arg, S2), " "), "\n"); end;

if PART = "A" then CAPK := 511; CAPF := 511; NODES := ShallowCopy(LISTA);
else CAPK := 200; CAPF := 2000; NODES := ShallowCopy(LISTB); fi;
for n in [2 .. CAPK] do
  if Phi(n) <= CAPF then Add(NODES, [n, 0, Phi(n)]); fi;   # i = 0 marks the cyclic group C_n
od;
if not IsBound(SKIP) then SKIP := []; fi;

RunA := function(nd)
  local K, id, dat, cls, c, F, P;
  if nd[2] = 0 then K := CyclicGroup(IsPcGroup, nd[1]); else K := SmallGroup(nd[1], nd[2]); fi;
  id := IdGroup(K);
  dat := TwAutData(K);
  if Size(dat.P) <> nd[3] then Wr("ERR aut", id, Size(dat.P), nd[3]); fi;
  cls := TwClasses(dat.Z, Int(CAPF / nd[3]));
  for c in cls do
    F := TwFMap(dat, c[1]);
    if Size(F) <> c[2] * nd[3] then Wr("ERR size", id, c[1]); fi;
    P := TwSmall(F);
    Wr("E", id[1], id[2], c[1], c[2], IdGroup(P)[1], IdGroup(P)[2], Size(Centre(P)), Exponent(dat.Z));
  od;
end;

RunB := function(nd)
  local K, id, nK, dat, cls, c, L, nL, ZL, inn, datL, sAL, need, clsA, a, F, idL, nP, lb, Zf, bZf, zA, hb;
  if nd[2] = 0 then K := CyclicGroup(IsPcGroup, nd[1]); else K := SmallGroup(nd[1], nd[2]); fi;
  id := IdGroup(K); nK := nd[1];
  dat := TwAutData(K);
  cls := TwClasses(dat.Z, Int(CAPF / nd[3]));
  nP := 0;
  # Lemma 9 prefilter: Z(F_B(K)) embeds (as a set) in Hom(B, Z(K)^{Aut K}) x Z(Aut K), and |L/Z(L)| <= |K| is needed.
  Zf := Subgroup(dat.Z, Filtered(AsList(dat.Z), z -> ForAll(GeneratorsOfGroup(dat.P), p -> Image(PreImagesRepresentative(dat.iso, p), z) = z)));
  bZf := AbelianInvariants(Zf); zA := Size(Centre(dat.P));
  for c in cls do
    hb := Product(List(c[1], t -> Product(List(bZf, y -> Gcd(t, y)))));
    if c[2] * nd[3] > nK * hb * zA then continue; fi;
    L := TwSmall(TwFMap(dat, c[1]));
    nL := Size(L); ZL := Centre(L); inn := nL / Size(ZL);
    if inn <= nK and nK mod inn = 0 and not IsTrivial(ZL) then lb := TwAutLB(L, ZL); else lb := infinity; fi;
    if lb <= nK then
      datL := TwAutData(L);
      sAL := Size(datL.P);
      nP := nP + 1;
      Wr("P", id[1], id[2], c[1], nL, Size(ZL), sAL, lb);
      if nK mod sAL = 0 then
        need := nK / sAL;
        clsA := Filtered(TwClasses(datL.Z, need), x -> x[2] = need);
        for a in clsA do
          F := TwSmall(TwFMap(datL, a[1]));
          if IdGroup(F) = id then
            if nL = nK then idL := IdGroup(L); else idL := [nL, -1]; fi;
            Wr("HIT", id[1], id[2], c[1], a[1], idL[1], idL[2], Exponent(dat.Z), Exponent(datL.Z));
          fi;
        od;
      fi;
    fi;
  od;
  Wr("D", nd[1], nd[2], Length(cls), nP);
end;

for j in [1 .. Length(NODES)] do
  if j mod NW = WK and not NODES[j]{[1, 2]} in SKIP then
    if PART = "A" then RunA(NODES[j]); else RunB(NODES[j]); fi;
    if PART = "A" then Wr("D", NODES[j][1], NODES[j][2]); fi;
  fi;
od;
Wr("FINISHED");
QUIT;
