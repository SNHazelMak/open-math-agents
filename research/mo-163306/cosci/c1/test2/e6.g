# E6: is the marked transfer V_v : G_v -> H_v^ab (H_v = G_v meet M) trivial?  Also V : P -> M^ab.
Read("cosci/c1/test2/lib.g");;
if not IsBound(lo) then lo := 1; fi;
if not IsBound(hi) then hi := 100000; fi;
if not IsBound(tlimit) then tlimit := 780000; fi;
TrImgTriv := function(G, H) return TrT(G, H)[2] = []; end;;
R := rec(all := 0, allTriv := 0, allPMtriv := 0, iso := 0, isoTriv := 0, isoPMtriv := 0, isoNonTrivEx := [],
         nonab := 0, nonabTriv := 0, nonabPMtriv := 0, t4inHvDer := 0, isoT4 := 0);;
start := Runtime();;
for i in [lo..Minimum(hi, NumberSmallGroups(n))] do
  P := SmallGroup(n, i);
  if Length(AbelianInvariants(P)) < 3 or not ForAny(AbelianInvariants(P), a -> a mod 4 = 0) then continue; fi;
  for mk in Case2Marks(P) do
    M := mk[1]; N := mk[2]; G := mk[3];
    H := List(G, g -> Intersection(g, M));
    triv := ForAll([1..3], v -> TrImgTriv(G[v], H[v]));
    pm := TrImgTriv(P, M);
    R.all := R.all + 1; if triv then R.allTriv := R.allTriv + 1; fi; if pm then R.allPMtriv := R.allPMtriv + 1; fi;
    if not IsAbelian(N) and not IsAbelian(M) then
      R.nonab := R.nonab + 1; if triv then R.nonabTriv := R.nonabTriv + 1; fi; if pm then R.nonabPMtriv := R.nonabPMtriv + 1; fi;
    fi;
    if not IsAbelian(N) and IdGroup(M) = IdGroup(N) then
      R.iso := R.iso + 1; if triv then R.isoTriv := R.isoTriv + 1; fi; if pm then R.isoPMtriv := R.isoPMtriv + 1; fi;
      if not triv and Length(R.isoNonTrivEx) < 5 then Add(R.isoNonTrivEx, [i, List([1..3], v -> TrT(G[v], H[v]))]); fi;
    fi;
  od;
  if Runtime() - start > tlimit then Print("partial through ", i, "\n"); break; fi;
od;
Print("ORDER ", n, " range ", lo, "..", hi, " time ", Runtime() - start, "\n");
Print(R, "\n");
QUIT;
