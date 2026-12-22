# Verifier: Observation in the elementary-centre case (p=2):
# a 2-generator 2-group Q with L=Phi(Q), |L : L^2[L,Q]| = 2 has cyclic centre.
SizeScreen([200,100]);;
for k in [3..8] do
  cnt:=[0,0];
  for i in [1..NrSmallGroups(2^k)] do
    Q:=SmallGroup(2^k,i);
    if RankPGroup(Q)<>2 then continue; fi;
    cnt[1]:=cnt[1]+1;
    L:=FrattiniSubgroup(Q);
    M:=ClosureGroup(Agemo(L,2),CommutatorSubgroup(L,Q));
    if Index(L,M)<>2 then continue; fi;
    cnt[2]:=cnt[2]+1;
    if not IsCyclic(Centre(Q)) then Print("COUNTEREXAMPLE ",[2^k,i],"\n"); fi;
  od;
  Print("order ",2^k," 2-gen ",cnt[1]," hyp ",cnt[2],"\n");
od;
Print("DONE\n");
QUIT;
