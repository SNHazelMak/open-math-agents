Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();

cases := [
  [ [16,3], [16,2], 16, 42784860775328234557735411889901537150 ],
  [ [16,3], [16,2], 16, 21905848716968056093551307990581687486335 ],
  [ [16,3], [32], 32, 83249150839585634398777855942198262 ],
  [ [32,9], [16], 16, 11173386608746697408489790737437056179507198 ],
  [ [64,123], [8], 8, 2928801490531862028180344059438719271261738639356 ],
  [ [128,65], [4], 4, 767761891905265081009713907208306835781371571320012735 ]
];

for c in cases do
  P := PcGroupCode(c[4],512);
  if IdGroup(P/Centre(P)) <> c[1]
      or SortedList(AbelianInvariants(Centre(P))) <> SortedList(c[2])
      or Exponent(Centre(P)) <> c[3] then
    ScreenFail(Concatenation("wrong reconstructed type ",String(c)));
  fi;
  A := AutSucc(P);
  if Size(A) <> 1024 then
    ScreenFail(Concatenation("wrong first successor order ",String(c)));
  fi;
  eA := Exponent(Centre(A));
  if eA < c[3] then
    Print("P5-BORDER pair=",c[1]," Z=",c[2]," |A|=",Size(A)," e=",c[3],">",eA,"\n");
  elif eA = c[3] then
    B := AutSucc(A);
    eB := Exponent(Centre(B));
    if eB >= c[3] then
      ScreenFail(Concatenation("no exponent obstruction ",String(c)));
    fi;
    Print("P5-BORDER pair=",c[1]," Z=",c[2]," |A|=",Size(A),
          " e=",c[3],"=",eA,">",eB," |B|=",Size(B),"\n");
  else
    ScreenFail(Concatenation("centre exponent increased ",String(c)));
  fi;
od;
ScreenPass();
QUIT;
