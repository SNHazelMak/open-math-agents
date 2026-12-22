Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

ClaimMinimum := 2048;;

Require := function(ok, reason)
  if not ok then
    ScreenFail(reason);
  fi;
end;;

# The stated sharp incoming example: every invariant is obtained from the
# constructed pc group rather than from a stored answer table.
P := PcGroupCode(22323884420291078593605869299931491779217398, 1024);;
Ctr := Center(P);;
I := P / Ctr;;
A := AutSucc(P);;

Require(Size(P) = 1024, "sharp witness order");
Require(IsPGroup(P) and IsPcGroup(P), "sharp witness is not a pc 2-group");
Require(Size(Ctr) = 64 and IsCyclic(Ctr), "sharp witness centre");
Require(IdGroup(Ctr) = [64, 1], "sharp witness centre type");
Require(Size(I) = 16, "sharp witness central quotient order");
Require(IsomorphismGroups(I, SmallGroup(16, 3)) <> fail,
        "sharp witness central quotient type");
Require(Size(I) <= 512, "central quotient exceeds theorem bound");
Require(Size(A) >= ClaimMinimum, "automorphism lower bound");
Require(Size(A) = 2048, "sharp automorphism order");
Require(IsomorphismGroups(A, P) = fail,
        "sharp edge is constant, not a nonconstant witness");

# Continue one edge to check that this sharp source is not smuggled into an
# all-2-groups orbit: the first automorphism group has 2048 elements, but its
# own automorphism group has an odd factor.
AA := AutSucc(A);;
Require(Size(AA) = 49152, "sharp witness second automorphism order");
Require(not IsPGroup(AA) or PrimePGroup(AA) <> 2,
        "sharp witness remains a 2-group after two steps");

# A concrete edge with the maximum claimed central-quotient order.  The
# conditional generator-rank prediction applies here and is checked directly.
D := DihedralGroup(IsPcGroup, 1024);;
Dctr := Center(D);;
DI := D / Dctr;;
AD := AutSucc(D);;
Require(Size(D) = 1024 and Size(Dctr) = 2 and Size(DI) = 512,
        "dihedral 512 quotient setup");
Require(IsPGroup(AD) and PrimePGroup(AD) = 2,
        "maximum-quotient edge leaves 2-groups");
Require(IsomorphismGroups(AD, D) = fail,
        "maximum-quotient edge is constant");
Require(RankPGroup(DI) <= 3,
        "central-transvection generator bound");

# The constant D8 orbit is outside the theorem.  Recording that distinction
# makes the nonconstant hypothesis operational in this screen.
D8 := SmallGroup(8, 3);;
FixedD8 := AutSucc(D8);;
Require(Size(D8) < ClaimMinimum, "D8 is no longer the constant small control");
Require(IsomorphismGroups(FixedD8, D8) <> fail,
        "constant D8 control is not fixed");

ScreenPass();
