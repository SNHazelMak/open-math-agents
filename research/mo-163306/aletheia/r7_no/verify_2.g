SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
if not IsBound(orders) then orders:=[16,32,64,128,256]; fi;
if not IsBound(lo) then lo:=1; fi;
if not IsBound(hi) then hi:=3200; fi;
PairIds:=function()
  local ids,file,stream,line,w;
  ids:=[];
  for file in ["search/out/pair_8_w0.txt","search/out/pair_8_w1.txt"] do
    stream:=InputTextFile(file);
    while true do
      line:=ReadLine(stream); if line=fail then break; fi;
      w:=SplitString(line," \r\n");
      if Length(w)>0 and w[1]="PAIR" then Add(ids,Int(w[3])); fi;
    od;
    CloseStream(stream);
  od;
  ids:=Set(ids); Assert(0,Length(ids)=3200);
  return ids{[lo..hi]};
end;;
R2:=Y->ClosureGroup(FrattiniSubgroup(DerivedSubgroup(Y)),CommutatorSubgroup(DerivedSubgroup(Y),Y));;
Check2:=function(P,M,N,G,s)
  local X,F,H,J,D,K,A,U,t,Z,Zn,Zm,Cm,z,fix,i,nu,L,c,W,S,ph,wit,psi,g,h,j,v,bad;
  s[1]:=s[1]+1;
  X:=DerivedSubgroup(P); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
  D:=Intersection(M,N); J:=Intersection(F,H);
  A:=List(G,g->Intersection(g,M)); U:=List(A,a->First(GeneratorsOfGroup(a),v->not v in D));
  t:=First(GeneratorsOfGroup(N),v->not v^2 in D); K:=ClosureGroup(M,t^2);
  wit:=Length(Set(G,IdGroup))=1;
  if wit then s[2]:=s[2]+1; fi;
  if Length(Set(A,IdGroup))=1 then
    s[3]:=s[3]+1; psi:=IsomorphismGroups(M,N);
    Assert(0,IsNormal(N,D) and IsNormal(N,Image(psi,D)) and IsCyclic(N/D)
      and IsElementaryAbelian(N/Image(psi,D)) and Length(Set(A,h->IdGroup(Image(psi,h))))=1);
  fi;
  if Length(Set(A,IdGroup))=3 then s[4]:=s[4]+1; fi;
  Zn:=Centre(N); Zm:=Centre(M); Z:=Centre(P); Cm:=Centralizer(P,M);
  if Centralizer(P,N)=Zn then
    s[5]:=s[5]+1;
    Assert(0,List(G,Centre)=List(U,v->Centralizer(Zn,v)) and Z=Centralizer(Zn,M));
    Assert(0,ForAll(Combinations(G,2),j->Intersection(Centre(j[1]),Centre(j[2]))=Z));
    z:=First(Elements(Z),v->v*t^-2 in D);
    Assert(0,IsSubgroup(D,Z) or z<>fail);
    Assert(0,not wit or (Length(Set(G,g->IdGroup(Centre(g))))=1 and IsSubgroup(D,Omega(Z,2,1))));
    if z<>fail and X<>H then
      s[6]:=s[6]+1;
      Assert(0,Cm=ClosureGroup(Zm,z) and IsAbelian(Cm) and ClosureGroup(M,Cm)=K and
        DerivedSubgroup(K)=H and Centre(K)=Cm);
    fi;
    if Cm=Zm then
      s[7]:=s[7]+1;
      Assert(0,Z=Intersection(Zm,Zn) and Z=Centralizer(Zm,t) and Centre(K)=Centralizer(Zm,t^2));
    fi;
  fi;
  fix:=[];
  for i in [1..3] do
    L:=ClosureGroup(F,List(GeneratorsOfGroup(N),v->Comm(v,U[i])));
    Add(fix,Number(Elements(N),v->Comm(v,U[i]) in F)/Size(F));
    Assert(0,DerivedSubgroup(G[i])=L and Index(G[i],L)=2*fix[i] and (L=F)=(fix[i]=Index(N,F)));
  od;
  nu:=Number(fix,v->v=Index(N,F)); s[8+nu]:=s[8+nu]+1;
  Assert(0,nu<>2 and (not wit or Length(Set(fix))=1));
  if nu<>3 then return; fi;
  c:=Comm(U[1],U[2]); ph:=FrattiniSubgroup(N); S:=List(U,v->v^2);
  Assert(0,IsSubgroup(F,CommutatorSubgroup(N,P)) and X=ClosureGroup(F,c) and c^2 in F);
  Assert(0,Product(S)*c^-1 in ph and ForAll(A,h->IsSubgroup(J,DerivedSubgroup(h))));
  W:=ClosureGroup(ph,S);
  Assert(0,W=FrattiniSubgroup(P) and RankPGroup(P)=RankPGroup(N)+2-LogInt(Index(W,ph),2));
  for i in [1..3] do
    Assert(0,RankPGroup(G[i])=1+LogInt(Index(N,ClosureGroup(ph,S[i])),2));
  od;
  if Length(Set(G,RankPGroup))=1 then
    Assert(0,ForAll(S,v->not v in ph) and (not c in ph or RankPGroup(P)=RankPGroup(N)));
  fi;
  if X=F then return; fi;
  s[12]:=s[12]+1;
  Assert(0,X=ClosureGroup(H,F) and Index(X,H)=2 and Index(X,F)=2 and Index(F,J)=2 and not c in F);
  Assert(0,DerivedSubgroup(K)=H and Index(K,H)=Index(P,X) and Index(P,X)=2*Index(N,F));
  Assert(0,J=CommutatorSubgroup(D,M) and IsSubgroup(J,CommutatorSubgroup(H,P)));
  psi:=NaturalHomomorphismByNormalSubgroup(M,J);
  Assert(0,PreImage(psi,Centre(Image(psi)))=D);
  for i in [1..3] do
    Assert(0,ForAll(Elements(N),v->(U[i]*v)^2*S[i]^-1 in ph));
  od;
  bad:=First(Elements(D),v->not (U[1]*v)^2*S[1]^-1 in F);
  if bad<>fail then
    if s[13]=0 then Print("b changes: ",IdGroup(P)," M ",IdGroup(M)," u=",U[1]," d=",bad," F=",GeneratorsOfGroup(F)," u^2=",S[1]," (ud)^2=",(U[1]*bad)^2,"\n"); fi;
    s[13]:=s[13]+1; Assert(0,not wit);
  fi;
  L:=CommutatorSubgroup(F,N);
  Assert(0,CommutatorSubgroup(F,P)=L and IsSubgroup(L,CommutatorSubgroup(X,N)));
  Assert(0,ForAll(G,g->R2(g)=R2(N) and CommutatorSubgroup(DerivedSubgroup(g),g)=L));
  Assert(0,R2(P)=ClosureGroup(R2(M),R2(N)) and IsSubgroup(J,R2(P)));
  if wit then Assert(0,R2(N)<>R2(P) and R2(M)<>R2(N) and Size(R2(N))=Size(R2(M))); fi;
  if RankPGroup(H)=2 and R2(M)<>R2(N) then
    s[14]:=s[14]+1;
    h:=FrattiniSubgroup(H); g:=FrattiniSubgroup(F); psi:=IsomorphismGroups(M,N);
    Assert(0,h=R2(M) and g=R2(N) and Index(J,h)=2 and Index(J,g)=2 and h<>g);
    Assert(0,J=ClosureGroup(h,g) and J=R2(P) and J=FrattiniSubgroup(X));
    Assert(0,IsSubgroup(g,CommutatorSubgroup(F,P)) and IsSubgroup(g,CommutatorSubgroup(H,N)) and IsSubgroup(h,CommutatorSubgroup(H,M)));
    Assert(0,AbelianInvariants(X/g)=[2,4] and IsElementaryAbelian(F/g) and IsCyclic(H/g) and IsCyclic(F/Image(psi,g)));
  fi;
end;;
Sweep2:=function(n)
  local ids,k,P,ms,tt,tr,M,s,start;
  if n=256 then ids:=PairIds(); else ids:=[1..NumberSmallGroups(n)]; fi;
  s:=List([1..14],i->0); start:=NanosecondsSinceEpoch();
  for k in [1..Length(ids)] do
    if NanosecondsSinceEpoch()-start>380000000000 then Print("resume at ",lo+k-1,"\n"); break; fi;
    P:=SmallGroup(n,ids[k]);
    if RankPGroup(P)<3 or not ForAny(AbelianInvariants(P),v->v mod 4=0) then continue; fi;
    ms:=EvKernelsToC4(P); tt:=EvTriples(P);
    for tr in tt[2] do
      for M in ms do
        if IdGroup(M)=IdGroup(tr[1]) and ClosureGroup(M,tr[1])=P then Check2(P,M,tr[1],tt[1]{tr[2]},s); fi;
      od;
    od;
  od;
  Print(n," ",s,"\n");
end;;
Print("marks witnesses descent H-distinct CPN central-remark both nu0 nu1 nu2 nu3 strict b-changes rank2-distinct\n");
for n in orders do Sweep2(n); od;
QUIT;
