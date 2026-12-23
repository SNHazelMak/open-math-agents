Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

requireDifferent := false;;

# Elementary abelianness and order are constant on subgroup conjugacy classes.
ElementaryRankR1 := function(G,p)
  local reps;
  reps := List(ConjugacyClassesSubgroups(G),Representative);
  return LogInt(Maximum(List(Filtered(reps,IsElementaryAbelian),Size)),p);
end;;

CheckR1 := function(p,maxPower)
  local k,n,i,P,Z,A,aid,phi,inside,r,s,strict,zaut,counts,total;
  Print("p=",p," counts: all, nonabelian with small center, equal order, ",
        "self, weak, weak with S<=Phi, full, weak violations, full violations\n");
  total := [0,0,0,0,0,0,0,0,0];
  for k in [1..maxPower] do
    n := p^k;
    counts := [NrSmallGroups(n),0,0,0,0,0,0,0,0];
    for i in [1..counts[1]] do
      P := SmallGroup(n,i);
      if IsAbelian(P) then continue; fi;
      Z := Center(P);
      if Size(Z)>p then continue; fi;
      counts[2] := counts[2]+1;
      # Test order before converting the automorphisms to a concrete group.
      if Size(AutomorphismGroup(P))<>n then continue; fi;
      A := AutSucc(P);
      if Size(A)<>n or not IsPGroup(A) then ScreenFail("Aut order mismatch"); fi;
      counts[3] := counts[3]+1;
      aid := IdGroup(A);
      if aid=[n,i] then
        counts[4] := counts[4]+1;
        if requireDifferent then continue; fi;
      fi;
      counts[5] := counts[5]+1;
      phi := FrattiniSubgroup(P);
      inside := ForAll(Z,x -> x^p<>One(P) or x in phi);
      if inside then counts[6] := counts[6]+1; fi;
      r := ElementaryRankR1(P,p);
      s := ElementaryRankR1(A,p);
      strict := inside and r=s;
      if strict then counts[7] := counts[7]+1; fi;
      zaut := Size(Center(A));
      Print("P=",[n,i]," Aut=",aid," ranks=",[r,s]," S<=Phi=",inside,
            " |Z(Aut)|=",zaut," full=",strict,"\n");
      if zaut<=p then
        counts[8] := counts[8]+1;
        if strict then
          counts[9] := counts[9]+1;
          ScreenFail(Concatenation("full counterexample P=",String([n,i]),
                     " Aut=",String(aid)," |Z(Aut)|=",String(zaut)));
        fi;
      fi;
    od;
    total := total+counts;
    Print("order ",n,": ",counts,"\n");
  od;
  Print("total p=",p,": ",total,"\n");
  return total;
end;;

twoR1 := CheckR1(2,8);;
threeR1 := CheckR1(3,6);;
if twoR1[4]=0 or twoR1[5]=0 then ScreenFail("missing boundary cases"); fi;
if twoR1[8]+threeR1[8]>0 then ScreenFail("weakened claim only"); fi;
ScreenPass();
