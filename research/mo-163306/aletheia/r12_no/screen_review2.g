SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
req2:=function(b,l) if not b then Error(l); fi; end;;
rad2:=function(G) local H; H:=DerivedSubgroup(G);
  return ClosureGroup(FrattiniSubgroup(H),CommutatorSubgroup(H,G)); end;;
scan2:=function(n,ids,cap)
  local T,c,i,P,g,h,X,U,L,G,a,b,d,s,y,V,Ms,Ns,N,M,D,F,A,B,J,H,gv,
        out,e,t,ev,pr,pairs,x,gens,K,phi,Z,layer,split,o,Q,dirs;
  T:=Runtime(); c:=ListWithIdenticalEntries(12,0);
  for i in ids do
    if Runtime()-T>cap then Print("budget reached before ",i,"\n"); break; fi;
    P:=SmallGroup(n,i); c[1]:=c[1]+1;
    gens:=GeneratorsOfGroup(P); phi:=FrattiniSubgroup(P); X:=DerivedSubgroup(P);
    for a in gens do for b in gens do
      h:=Comm(a,b); c[2]:=c[2]+1;
      req2((b*a)^2=b^2*a^2*h^a and Comm(a^2,b)=h^a*h and Comm(a,b^2)=h*h^b,"3ab,26");
    od;od;
    H:=X;
    if IsAbelian(H) and IsSubgroup(Centre(P),CommutatorSubgroup(H,P)) then
      Z:=Intersection(H,Centre(P)); L:=TrivialSubgroup(P); c[3]:=c[3]+1;
      for g in gens do
        req2(IsSubgroup(Centralizer(H,g),Z),"3f,28");
        L:=ClosureGroup(L,CommutatorSubgroup(H,Group(g)));
      od;
      req2(L=CommutatorSubgroup(H,P),"3f");
    fi;
    if not ForAny(AbelianInvariants(P),u->u>=4) or RankPGroup(P)<2 then continue; fi;
    V:=MaximalSubgroups(P); Ms:=[]; Ns:=[];
    for G in V do
      U:=FrattiniSubgroup(G);
      out:=Filtered(gens,g->not g in G and g^2 in U);
      for g in out do
        c[4]:=c[4]+1;
        req2(phi=ClosureGroup(U,List(GeneratorsOfGroup(G),x->Comm(x,g))),"3c");
        if g^2=One(P) then
          c[5]:=c[5]+1;
          req2(rad2(P)=ClosureGroup(FrattiniSubgroup(X),CommutatorSubgroup(X,G)) and
            X=ClosureGroup(DerivedSubgroup(G),CommutatorSubgroup(G,Group(g))),"3e,15");
        fi;
      od;
      for U in MaximalSubgroups(G) do
        if not IsSubgroup(U,X) then continue; fi;
        if IsSubgroup(U,phi) then
          if not U in Ns then Add(Ns,U); fi;
        else Add(Ms,U); fi;
      od;
    od;
    Ms:=List(Ms,m->[m,IdGroup(m)]);
    for N in Ns do
      gv:=Filtered(V,g->IsSubgroup(g,N)); c[6]:=c[6]+1;
      req2(Length(gv)=3 and phi=Iterated(List(gv,FrattiniSubgroup),ClosureGroup),"3d");
      pairs:=Filtered(Ms,s->s[2]=IdGroup(N));
      if pairs=[] then continue; fi;
      pr:=List(gv,g->Collected(List(AsList(g),Order)));
      F:=DerivedSubgroup(N); B:=FrattiniSubgroup(N);
      dirs:=List(gv,G->First(AsList(G),x->not x in N and x^2=One(P)));
      req2(ForAll(gv,g->IsSubgroup(rad2(g),rad2(N))),"15");
      for s in pairs do
        M:=s[1]; D:=Intersection(M,N);
        if Index(P,D)=8 then
          c[7]:=c[7]+1; K:=ClosureGroup(M,N);
          req2(Number(pr,x->x=pr[Position(gv,K)])=1,"1");
        else
          c[8]:=c[8]+1; H:=DerivedSubgroup(M); J:=Intersection(H,F);
          A:=FrattiniSubgroup(M); t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
          req2(Index(P,D)=16 and RankPGroup(P)>=3 and t<>fail,"1");
          req2(ForAll(dirs,x->x=fail or x in M or x*t^-2 in M),"2c");
          req2(Index(phi,B)=2*Index(ClosureGroup(A,CommutatorSubgroup(M,Group(t))),A),"5iii L");
          if Intersection(B,D)=F then
            c[9]:=c[9]+1;
            req2(Index(ClosureGroup(B,H),B)=Index(F,J),"32a");
            ev:=ClosureGroup(D,t^2);
            req2(ForAll(AsList(N),x->(x^2 in F)=(x in ev)),"19 N");
          fi;
          if not fail in dirs then
            c[10]:=c[10]+1;
            req2(Index(N,ClosureGroup(B,D))=2 and ForAll(gv,g->
              FrattiniSubgroup(g)=ClosureGroup(B,DerivedSubgroup(g))),"5i");
            if Intersection(B,D)=F then
              c[11]:=c[11]+1;
              for o in [1..3] do
                G:=gv[o]; K:=ClosureGroup(ev,dirs[o]);
                req2(ForAll(AsList(G),x->(x^2 in DerivedSubgroup(G))=(x in K)),"19 G");
              od;
            fi;
          fi;
        fi;
        if Length(Set(pr))=1 and Length(Set(List(gv,IdGroup)))=1 then
          c[12]:=c[12]+1;
          req2(not fail in dirs and Index(phi,B)>=4 and RankPGroup(N)>=4,"2b,4,5,6,7");
          # Every remaining witness lemma requires an order outside this sweep.
          req2(n>=2048,"8-14"); req2(n>=4096,"15-29b"); req2(n>=8192,"30-33");
        fi;
      od;
    od;
  od;
  Print(n," ",c," cpu ",Runtime()-T,"\n");
end;;
if IsBoundGlobal("UpperR2") then
  scan2(256,Union([27168,54254],List([0..QuoInt(NrSmallGroups(256)-2,43)],i->2+43*i)),305000);
else
  for n2 in [16,32,64,128] do scan2(n2,[1..NrSmallGroups(n2)],315000); od;
fi;
Print("REVIEW2 DONE\n");
QUIT;
