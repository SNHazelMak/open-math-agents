# Run in mo-163306. Optional globals: orders, lo, hi (the latter two index the 256 shortlist).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
if not IsBound(orders) then orders := [16,32,64,128,256]; fi;
if not IsBound(lo) then lo := 1; fi;
if not IsBound(hi) then hi := 100000; fi;
if not IsBound(strictOnly) then strictOnly := false; fi;
shownAsymmetry := false;;

ShortList := function()
  local ids, f, s, line, w, ranges;
  ids := []; ranges := [];
  for f in ["search/out/pair_8_w0.txt","search/out/pair_8_w1.txt"] do
    s := InputTextFile(f);
    while true do
      line := ReadLine(s); if line=fail then break; fi;
      w := SplitString(line," \n");
      if w[1]="PAIR" then AddSet(ids,Int(w[3]));
      elif w[1]="PDONE" then Append(ranges,[Int(w[3])..Int(w[4])]); fi;
    od;
    CloseStream(s);
  od;
  Assert(0,Set(ranges)=[1..NumberSmallGroups(256)]);
  Print("PAIR shortlist ",Length(ids),"\n");
  return ids{[lo..Minimum(hi,Length(ids))]};
end;;

RR := Y->ClosureGroup(CommutatorSubgroup(DerivedSubgroup(Y),Y),
                         List(GeneratorsOfGroup(DerivedSubgroup(Y)),y->y^2));;
Tally := rec();;
Bump := function(key) if IsBound(Tally.(key)) then Tally.(key):=Tally.(key)+1; else Tally.(key):=1; fi; end;;
TestMark := function(P,M,N,G,S)
  local F,H,J,X,D,A,U,T,nu,RN,RM,RP,FN,phiF,phiH,key,Xb;
  S[1]:=S[1]+1;
  F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); X:=DerivedSubgroup(P);
  if X=F then return; fi;
  D:=Intersection(M,N); A:=List(G,g->Intersection(g,M));
  U:=List(A,a->First(GeneratorsOfGroup(a),u->not u in D));
  if not ForAll(U,u->IsSubgroup(F,CommutatorSubgroup(N,Group(u)))) then return; fi;
  S[2]:=S[2]+1;
  T:=First(GeneratorsOfGroup(N),t->not t^2 in D);
  J:=Intersection(F,H); RN:=RR(N); RM:=RR(M); RP:=RR(P); FN:=CommutatorSubgroup(F,N);
  Assert(0,ForAll(G,g->RR(g)=RN));
  Assert(0,RP=ClosureGroup(RM,RN) and IsSubgroup(J,RP) and J=CommutatorSubgroup(D,M));
  Assert(0,CommutatorSubgroup(F,P)=FN and IsSubgroup(FN,CommutatorSubgroup(X,N)));
  Assert(0,IsSubgroup(J,CommutatorSubgroup(H,P)));
  phiF:=FrattiniSubgroup(F); phiH:=FrattiniSubgroup(H);
  key:=Concatenation("dH",String(RankPGroup(H)),"_RN=PhiF:",String(RN=phiF),"_RM=PhiH:",String(RM=phiH),
        "_RM=RN:",String(RM=RN),"_RN<J:",String(RN<>J),"_dX",String(RankPGroup(X)),
        "_tTrivMab:",String(IsSubgroup(H,CommutatorSubgroup(M,Group(T)))));
  Bump(key);
  if RankPGroup(X)=2 and RankPGroup(F)=2 and IsSubgroup(phiF,CommutatorSubgroup(F,X)) then
    Xb:=X/phiF; Assert(0,IdGroup(Xb)=[8,2]);
    Assert(0,IsCyclic(H/phiF) and Size(H/phiF)=4);
    S[3]:=S[3]+1;
  fi;
end;;RunChecks := function(n)
  local ids,S,i,P,Ms,tt,tr,M,id,now,start,k;
  if n=256 then ids:=ShortList(); else ids:=[1..NumberSmallGroups(n)]; fi;
  S:=[0,0,0];
  now:=function() if IsBound(NanosecondsSinceEpoch) then return QuoInt(NanosecondsSinceEpoch(),10^6); else return Runtime(); fi; end;
  start:=now();
  for k in [1..Length(ids)] do
    i:=ids[k]; P:=SmallGroup(n,i);
    if Length(AbelianInvariants(P))<3 or not ForAny(AbelianInvariants(P),a->a mod 4=0) then continue; fi;
    Ms:=EvKernelsToC4(P); tt:=EvTriples(P);
    for tr in tt[2] do
      if strictOnly and (Index(DerivedSubgroup(P),DerivedSubgroup(tr[1]))<>2 or
        not ForAll(tt[1]{tr[2]},g->DerivedSubgroup(g)=DerivedSubgroup(tr[1]))) then continue; fi;
      id:=IdGroup(tr[1]);
      for M in Ms do
        if IdGroup(M)=id and Size(ClosureGroup(M,tr[1]))=n then
          TestMark(P,M,tr[1],tt[1]{tr[2]},S);
        fi;
      od;
    od;
    if now()-start>390000 then Print("partial through index ",k," id ",i,"\n"); break; fi;
  od;
  Print(n," ",S," time(ms) ",now()-start,"\n",Tally,"\n");
end;;
Print("order [marks, strict nu3, d(X)=2 & [F,X]<=Phi(F) checked]\n");
for ord in orders do RunChecks(ord); od;
QUIT;


