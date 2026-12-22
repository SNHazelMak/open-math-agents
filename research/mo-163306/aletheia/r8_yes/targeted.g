SizeScreen([4000,24]);; LoadPackage("smallgrp");; LoadPackage("io");;
Read("build.g");;
StartTarget8:=IO_gettimeofday().tv_sec;;
Target8:=function(tag,D,g,a,b,t,d)
  local e,p,P,M,N,E,md,nd,paired,proper,r4,F;
  if IO_gettimeofday().tv_sec-StartTarget8>400 then Error("LIMIT"); fi;
  e:=AsList(D);
  p:=BuildOn8(D,g,Concatenation(List([a,b,t],h->List(h,x->Position(e,x))),[Position(e,d)]));
  P:=p[1]; M:=p[2]; N:=p[3]; E:=p[4];
  md:=DerivedSubgroup(M); nd:=DerivedSubgroup(N);
  r4:=X->Product(AbelianInvariants(X),i->Minimum(4,i));
  if tag="pair" or tag="proper" then
    paired:=0; proper:=0;
    for F in NormalSubgroups(M) do
      if Size(F)<>Size(E) or not IsAbelian(F) or AbelianInvariants(M/F)<>[4] then continue; fi;
      if ClosureGroup(E,F)=M then
        paired:=paired+1;
        if Size(md)>4 or not IsElementaryAbelian(md) then Error("pairing"); fi;
      else
        proper:=proper+1;
        if not IsSubgroup(Centralizer(M,E),F) then Error("proper product"); fi;
      fi;
    od;
    if (tag="pair" and paired=0) or (tag="proper" and proper=0) then Error("not exercised"); fi;
    Print("CYCLIC ",Size(P)," ",tag," paired ",paired," proper ",proper," derived ",Size(md),"\n");
  elif tag="rank3" or tag="parity" then
    if RankPGroup(M)<>RankPGroup(N) or r4(M)=r4(N) then Error("rank or mod four"); fi;
    if tag="rank3" and (r4(M)<>64 or not r4(N) in [32,128]) then Error("rank three chain"); fi;
    if IsSubgroup(nd,CommutatorSubgroup(E,M)) then Error("not faithful"); fi;
    if tag="parity" then
      if Number(AbelianInvariants(M),i->i>=4) mod 2<>0 or
         Number(AbelianInvariants(N),i->i>=4) mod 2<>1 then Error("parity"); fi;
    fi;
    Print("MOD4 ",Size(P)," ",tag," rank ",RankPGroup(M)," orders ",r4(M)," ",r4(N),"\n");
  elif tag="chain5" then
    if AbelianInvariants(M)<>[2,2,2,4] or AbelianInvariants(N)<>[2,2,2,4]
       or Size(md)<>4 or Size(nd)<>4 or Size(DerivedSubgroup(P))<>16
       or not IsTrivial(Intersection(md,nd)) or not IsSubgroup(Centre(P),md)
       or Size(CommutatorSubgroup(nd,N))<>2 then Error("rank five normal form"); fi;
    Print("CHAIN5 ",Size(P)," ",AbelianInvariants(N)," ",NilpotencyClassOfGroup(M)," ",NilpotencyClassOfGroup(N),"\n");
  fi;
end;;
Fixtures8:=function()
  local n,D,g,b,t,a,x,y,s,j,H;
  for n in [8,16,32,64] do
    D:=AbelianGroup(List([1..LogInt(n,2)],i->2));
    g:=MinimalGeneratingSet(D); b:=ShallowCopy(g); t:=ShallowCopy(g);
    b[2]:=g[1]*g[2]; t[2]:=g[3]; t[3]:=g[2]*g[3];
    Target8("parity",D,g,g,b,t,One(D));
    if n=32 then
      b:=ShallowCopy(g); b[1]:=g[1]*g[2];
      a:=ShallowCopy(g); a[1]:=g[1]*g[4]; a[4]:=g[4]*g[5];
      Target8("chain5",D,g,a,b,t,g[5]);
    fi;
    if n<32 then continue; fi;
    D:=AbelianGroup(Concatenation([4],List([1..LogInt(n,2)-2],i->2)));
    g:=GeneratorsOfGroup(D); if Order(g[1])<>4 then Error("basis"); fi;
    b:=ShallowCopy(g); t:=ShallowCopy(g);
    b[1]:=g[1]*g[2]; t[2]:=g[3]; t[3]:=g[2]*g[3];
    Target8("pair",D,g,g,b,t,One(D));
    Target8("proper",D,g,g,g,t,g[4]);
    D:=AbelianGroup(Concatenation([4,4],List([1..LogInt(n,2)-4],i->2)));
    g:=GeneratorsOfGroup(D); x:=g[1]; y:=g[2]; s:=g[3];
    b:=ShallowCopy(g); b[1]:=x*s;
    t:=ShallowCopy(g); t[1]:=y; t[2]:=(x*y)^-1;
    for j in [1,-1] do
      a:=ShallowCopy(g); a[1]:=x^j; a[2]:=y^j;
      if n=32 then Target8("rank3",D,g,a,b,t,One(D));
      else Target8("parity",D,g,a,b,t,One(D)); fi;
    od;
  od;
  H:=First(AllSmallGroups(Size,32),h->AbelianInvariants(h)=[4,4] and Exponent(h)=4 and not IsAbelian(h));
  D:=DirectProduct(H,CyclicGroup(2)); g:=List(MinimalGeneratingSet(H),h->Image(Embedding(D,1),h));
  s:=First(GeneratorsOfGroup(D),h->not h in Image(Embedding(D,1)));
  Add(g,s); x:=g[1]; y:=g[2];
  Target8("rank3",D,g,g,[x*s,y,s],[y,(x*y)^-1,s],One(D));
end;;
Fixtures8();
Print("ALLDONE\n");
QUIT;
