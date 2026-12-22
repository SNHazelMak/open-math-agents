# T1 verifier 1: inequality (6) and the |I'| bound on a sample of order-256 groups
# (every 4th id), plus all of order 128 with class>=3 through a separate quick pass.
SizeScreen([200,40]);;
Chk6 := function(G)
  local I,Q,v,h,ab,dp,ub;
  I:=G/Centre(G); Q:=I/Centre(I);
  if Size(Q)=1 then return true; fi;
  v:=LogInt(Size(Q),2); h:=LogInt(Exponent(Q),2);
  if h<1 or h>v-1 then return false; fi;
  ab:=Reversed(SortedList(List(AbelianInvariants(G),x->LogInt(x,2))));
  if Length(ab)<2 then return false; fi;
  dp:=Sum([h..v-1]);
  ub:=h+dp+ab[2]+Sum(ab{[2..Length(ab)]});
  return LogInt(Size(DerivedSubgroup(I)),2)<=dp and LogInt(Size(I),2)<=ub;
end;;
cnt:=0;; bad:=[];; tight:=0;;
for i in Filtered([1..NrSmallGroups(256)],j->j mod 4=1) do
  G:=SmallGroup(256,i);
  if NilpotencyClassOfGroup(G)>=3 then
    cnt:=cnt+1;
    if not Chk6(G) then Add(bad,i); fi;
  fi;
od;
Print("order 256 sample class>=3 tested=",cnt," failures=",bad,"\n");
cnt:=0;;
for n in [512] do
  for i in Filtered([1..NrSmallGroups(512)],j->j mod 20011=1) do
    G:=SmallGroup(n,i);
    if NilpotencyClassOfGroup(G)>=3 then
      cnt:=cnt+1;
      if not Chk6(G) then Add(bad,[n,i]); fi;
    fi;
  od;
od;
Print("order 512 sparse sample class>=3 tested=",cnt," failures=",bad,"\n");
if bad=[] then Print("T1 VER1 Q6 PASS\n"); else Print("T1 VER1 Q6 FAIL\n"); fi;
QUIT;

