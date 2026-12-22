# Rebuild the Part A images not covered by the untwisted noncyclic Aut census.
C1Large := true;;
Read("C1v_ver2.g");
CheckEdges := function()
  local file,l,row,id,t,target,prev,K,A,L,stats;
  stats := [0,0,0]; prev := fail;
  for file in [0..2] do
    for l in SplitString(StringFile(Concatenation("../g10/C1_check2_out_A_",String(file),".txt")),"\n\r") do
      if Length(l)=0 or l[1]<>'E' then continue; fi;
      row := SplitString(l," ");
      id := List(row{[2,3]},Int);
      t := List(Filtered(SplitString(row[4],"[],"),s -> not IsEmpty(s)),Int);
      if id<>prev then
        K := SmallGroup(id);
        prev := id; A := fail;
      fi;
      if IsEmpty(t) and not IsCyclic(K) then
        stats[1] := stats[1]+1;
        continue;
      fi;
      if A=fail then A := AutomorphismGroup(K); fi;
      L := Build(K,A,t);
      target := List(row{[6,7]},Int);
      if Size(L)<>target[1] or IdGroup(L)<>target or Size(Centre(L))<>Int(row[8])
        or Exponent(Centre(K))<>Int(row[9]) then Error("Part A mismatch ",row); fi;
      if IsEmpty(t) then stats[2] := stats[2]+1; else stats[3] := stats[3]+1; fi;
      if (stats[2]+stats[3]) mod 250=0 then Print("checked ",stats,"\n"); fi;
    od;
  od;
  Print("DONE ",stats,"\n");
end;;
CheckEdges();
QUIT;
