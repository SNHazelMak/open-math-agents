# Prefilter for the order-1024 amalgam search: Y = SmallGroup(256,i), nonabelian, |Y'| = 4,
# d(Y) <= 5, and Lemma 2 (some C4-kernel has the same IdGroup as some C2^2-kernel).
# Usage: set LO, HI, TAG before reading. Prints PASS lines; stops starting new ids after 500 s.
SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");;
t0 := NanosecondsSinceEpoch();; lastDone := LO-1;; cnt := rec(nab:=0, d4:=0, rk:=0, pass:=0, bigrank:=0);;
for i in [LO..HI] do
  if NanosecondsSinceEpoch() - t0 > 500*10^9 then break; fi;
  Y := SmallGroup(256, i);
  if not IsAbelian(Y) then
    cnt.nab := cnt.nab + 1;
    DY := DerivedSubgroup(Y);
    if Size(DY) = 4 then
      cnt.d4 := cnt.d4 + 1;
      r := RankPGroup(Y);
      if r > 5 then cnt.bigrank := cnt.bigrank + 1; Print("BIGRANK ", i, " d=", r, "\n");
      else
        cnt.rk := cnt.rk + 1;
        ia := Set(List(AmC4Kernels(Y), IdGroup));
        if ia <> [] then
          ib := Set(List(AmV4Kernels(Y), IdGroup));
          if Intersection(ia, ib) <> [] then
            cnt.pass := cnt.pass + 1;
            Print("PASS ", i, " d=", r, " cl=", NilpotencyClassOfGroup(Y), " Yd=", IdGroup(DY), " cen=", IsSubset(Centre(Y), DY), " common=", Intersection(ia, ib), "\n");
          fi;
        fi;
      fi;
    fi;
  fi;
  lastDone := i;
od;
Print("STOP ", TAG, " lastDone=", lastDone, " ", cnt, "\n");
QUIT;
