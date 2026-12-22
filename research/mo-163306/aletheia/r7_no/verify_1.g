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

ReviewR := Y->ClosureGroup(CommutatorSubgroup(DerivedSubgroup(Y),Y),
                         List(GeneratorsOfGroup(DerivedSubgroup(Y)),y->y^2));;
TestMark := function(P,M,N,G,S)
  local F,H,J,X,D,K,U,T,A,ZG,ZN,ZM,ZP,nfix,nu,c,L,Zmod,phi,eqG,eqH,i;
  S[1]:=S[1]+1;
  F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); X:=DerivedSubgroup(P);
  D:=Intersection(M,N); A:=List(G,g->Intersection(g,M));
  U:=List(A,a->First(GeneratorsOfGroup(a),u->not u in D));
  T:=First(GeneratorsOfGroup(N),t->not t^2 in D);
  K:=ClosureGroup(M,T^2); eqG:=Length(Set(G,IdGroup)); eqH:=Length(Set(A,IdGroup));
  if eqG=1 then S[2]:=S[2]+1; fi;
  if eqH=1 then S[3]:=S[3]+1; fi;
  if eqH=3 then S[4]:=S[4]+1; fi;
  ZN:=Centre(N); ZM:=Centre(M); ZP:=Centre(P);
  if not shownAsymmetry and X<>F and Centralizer(P,N)=ZN and Centralizer(P,M)<>ZM then
    Print("one-sided example: ",IdGroup(P)," ",IdGroup(N)," ",List(G,IdGroup),
      " centralizer indices ",Index(Centralizer(P,M),ZM)," ",Index(Centralizer(P,N),ZN),"\n");
    shownAsymmetry:=true;
  fi;
  if Centralizer(P,N)=ZN and Centralizer(P,M)=ZM then
    S[5]:=S[5]+1; ZG:=List(G,Centre);
    Assert(0,ZG=List(U,u->Centralizer(ZN,u)));
    Assert(0,ZP=Intersection(ZM,ZN) and ZP=Centralizer(ZN,M) and ZP=Centralizer(ZM,T));
    Assert(0,Centre(K)=Centralizer(ZM,T^2) and IsSubgroup(D,ZP));
    Assert(0,ForAll(Combinations([1..3],2),z->Intersection(ZG[z[1]],ZG[z[2]])=ZP));
    Assert(0,eqG<>1 or Length(Set(ZG,IdGroup))=1);
  fi;
  nfix:=List(U,u->Number(Elements(N),n->Comm(n,u) in F)/Size(F));
  nu:=Number(nfix,b->b=Index(N,F)); S[6+nu]:=S[6+nu]+1;
  Assert(0,nu<>2 and (eqG<>1 or Length(Set(nfix))=1));
  for i in [1..3] do
    L:=ClosureGroup(F,List(GeneratorsOfGroup(N),n->Comm(n,U[i])));
    Assert(0,L=DerivedSubgroup(G[i]) and Index(G[i],L)=2*nfix[i]);
    Assert(0,(L=F)=(nfix[i]=Index(N,F)));
  od;
  if nu<>3 then return; fi;
  c:=Comm(U[1],U[2]); J:=Intersection(F,H); phi:=FrattiniSubgroup(N);
  Assert(0,IsSubgroup(F,CommutatorSubgroup(N,P)) and X=ClosureGroup(F,c) and Index(X,F)<=2);
  Assert(0,ForAll(A,a->IsSubgroup(J,DerivedSubgroup(a))));
  Assert(0,IsSubgroup(J,CommutatorSubgroup(D,M)) and IsSubgroup(F,CommutatorSubgroup(M,Group(T))));
  Assert(0,Product(U,u->u^2)*c^-1 in phi);
  L:=ClosureGroup(phi,List(U,u->u^2));
  Assert(0,L=FrattiniSubgroup(P) and L<>phi);
  Assert(0,RankPGroup(P)=RankPGroup(N)+2-LogInt(Index(L,phi),2));
  if Length(Set(G,RankPGroup))=1 then
    Assert(0,ForAll(U,u->not u^2 in phi));
    Assert(0,not c in phi or RankPGroup(P)=RankPGroup(N));
  fi;
  for i in [1..3] do
    Assert(0,ForAll(Elements(N),n->(U[i]*n)^2*U[i]^-2 in phi));
    Assert(0,RankPGroup(G[i])=1+LogInt(Index(N,ClosureGroup(phi,U[i]^2)),2));
  od;
  if X=F then return; fi;
  S[10]:=S[10]+1;
  Assert(0,F<>H and X=ClosureGroup(F,H) and Index(F,J)=2 and Index(X,H)=2);
  Assert(0,not c in F and c^2 in F);
  Assert(0,J=CommutatorSubgroup(D,M) and IsSubgroup(J,ReviewR(P)));
  Assert(0,CommutatorSubgroup(F,P)=CommutatorSubgroup(F,N));
  Assert(0,IsSubgroup(CommutatorSubgroup(F,N),CommutatorSubgroup(X,N)));
  Assert(0,ReviewR(P)=ClosureGroup(ReviewR(M),ReviewR(N)));
  Assert(0,ForAll(G,g->ReviewR(g)=ReviewR(N)));
  if c in phi then
    if S[11]=0 then Print("cbar zero: ",IdGroup(P)," ",IdGroup(N)," ",List(G,IdGroup),"\n"); fi;
    S[11]:=S[11]+1;
  fi;
  Assert(0,DerivedSubgroup(K)=H and IsSubgroup(H,CommutatorSubgroup(M,Group(T^2))));
  Assert(0,Index(K,H)=Index(P,X) and Index(P,X)=2*Index(N,F));
  Zmod:=function(Y,R) return Filtered(Elements(Y),y->ForAll(GeneratorsOfGroup(Y),z->Comm(y,z) in R)); end;
  Assert(0,Set(Zmod(M,J))=Set(Elements(D)));
  L:=IsomorphismGroups(M,N);
  Assert(0,Index(F,Image(L,J))=2 and Set(Zmod(N,Image(L,J)))=Set(Elements(Image(L,D))));
end;;

RunChecks := function(n)
  local ids,S,i,P,Ms,tt,tr,M,id,now,start,k;
  if n=256 then ids:=ShortList(); else ids:=[1..NumberSmallGroups(n)]; fi;
  S:=[0,0,0,0,0,0,0,0,0,0,0];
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
  Print(n," ",S," time(ms) ",now()-start,"\n");
end;;
Print("order [marks, G-all, H-all, H-distinct, self-centralizers, nu0, nu1, nu2, nu3, nu3-X>F, cbar=0 among those]\n");
for ord in orders do RunChecks(ord); od;
QUIT;
