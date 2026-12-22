# Product family: P = A x B, N = A x B0, M = A0 x B (Lemma 3 of draft_1).  Witness iff the three overgroups of B0
# in B are pairwise isomorphic and A0 x B ~ A x B0.  Search |P| in {512, 1024} with IdGroup certificates (order <= 256).
SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");;
t0 := NanosecondsSinceEpoch();;
Bs := [];;
for nb in [4, 8, 16, 32, 64] do for j in [1..NrSmallGroups(nb)] do
  B := SmallGroup(nb, j);
  for B0 in AmV4Kernels(B) do
    if RankPGroup(B) > (function(H) if Size(H)=1 then return 0; fi; return RankPGroup(H); end)(B0) + 1 then continue; fi;
    q := NaturalHomomorphismByNormalSubgroup(B, B0);
    ovs := List(Filtered(AllSubgroups(Image(q)), H -> Size(H) = 2), H -> PreImage(q, H));
    ids := List(ovs, IdGroup);
    if ids[1] = ids[2] and ids[1] = ids[3] then Add(Bs, [nb, j, B0]); fi;
  od;
od; od;
Print("valid (B,B0): ", List(Bs, x -> [x[1], x[2], IdGroup(x[3])]), "\n");
hits := 0;; tests := 0;;
for x in Bs do
  B := SmallGroup(x[1], x[2]); B0 := x[3];
  for na in [8, 16, 32, 64, 128] do
    if na * x[1] < 512 or na * x[1] > 1024 then continue; fi;
    for i in [1..NrSmallGroups(na)] do
      if NanosecondsSinceEpoch() - t0 > 540*10^9 then Print("TIMEGUARD at B=", x{[1,2]}, " A=", [na, i], "\n"); break; fi;
      A := SmallGroup(na, i);
      tgt := IdGroup(DirectProduct(A, B0));
      for A0 in AmC4Kernels(A) do
        tests := tests + 1;
        if IdGroup(DirectProduct(A0, B)) = tgt then hits := hits + 1; Print("HIT B=", x{[1,2]}, " B0=", IdGroup(B0), " A=", [na, i], " A0=", IdGroup(A0), "\n"); fi;
      od;
    od;
  od;
od;
Print("STOP tests=", tests, " hits=", hits, " secs=", Int((NanosecondsSinceEpoch()-t0)/10^9), "\n");
QUIT;
