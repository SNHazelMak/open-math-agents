# Direct-square construction: P = XX x XX, N = XX x Xb, M = Xa x XX, tau on 2nd factor cycles the G_i.
# Need: Xb <| XX, XX/Xb = C2^2, an element of 3-power order in Stab_Aut(XX)(Xb) acting nontrivially on XX/Xb,
# and Xa <| XX with XX/Xa = C4 and Xa ~ Xb.
SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");;
t0 := NanosecondsSinceEpoch();; lastDone := 0;;
for n in ORDERS do
 for i in [1..NrSmallGroups(n)] do
  if NanosecondsSinceEpoch() - t0 > 500*10^9 then break; fi;
  XX := SmallGroup(n, i);
  if IsAbelian(XX) then continue; fi;
  las := AmC4Kernels(XX);
  if las = [] then continue; fi;
  A := AutomorphismGroup(XX);
  if Size(A) mod 3 <> 0 then continue; fi;
  ia := Set(List(las, IdGroup));
  for Xb in AmV4Kernels(XX) do
    if not IdGroup(Xb) in ia then continue; fi;
    st := Stabilizer(A, Xb, function(H, a) return Image(a, H); end);
    if Size(st) mod 3 <> 0 then continue; fi;
    # element of order 3 in st; does it act nontrivially on XX/Xb?  (Lemma: a 3-element fixing Xb acts on XX/Xb = C2^2.)
    s3 := SylowSubgroup(st, 3);
    q := NaturalHomomorphismByNormalSubgroup(XX, Xb);
    ok := ForAny(GeneratorsOfGroup(s3), g -> ForAny(GeneratorsOfGroup(XX), x -> not Image(g, x) * x^-1 in Xb));
    if ok then Print("HIT XX=", [n, i], " Xb=", IdGroup(Xb), " |A|=", Size(A), "\n"); fi;
  od;
  lastDone := [n, i];
 od;
od;
Print("STOP lastDone=", lastDone, "\n");
QUIT;

