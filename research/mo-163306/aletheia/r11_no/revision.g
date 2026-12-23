SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Check the classification arguments without matching N-side and M-side classes.
RevisionActions:=function()
  local Y,B,O,A,i,p,inv,rank,diff,stab,Z,L,S,U,c,au,r,R,Q,sz,proj,szs,
        ns,ms,cs,g,s,X,T,k,f,gen,nreg,n;
  Y:=AbelianGroup(IsPcGroup,[4,4,2,2]); B:=FrattiniSubgroup(Y); O:=Omega(Y,2,1);
  A:=AutomorphismGroup(Y); i:=NiceMonomorphism(A); p:=NiceObject(A);
  inv:=a->PreImagesRepresentative(i,a);
  diff:=function(a,H) return Subgroup(Y,List(GeneratorsOfGroup(H),x->x^-1*Image(a,x))); end;
  proj:=H->ClosureGroup(B,H);
  rank:=H->LogInt(Index(proj(H),B),2);
  stab:=function(H)
    local st;
    st:=Stabilizer(p,H,function(D,a) return Image(inv(a),D); end);
    return SubgroupProperty(st,a->IsSubgroup(H,diff(inv(a),Y)));
  end;
  Z:=First(AllSubgroups(Y),H->Index(Y,H)=4 and IsCyclic(Y/H));
  T:=Intersection(Z,O);
  ns:=[0,0,0,0]; nreg:=0;
  for c in ConjugacyClassesSubgroups(stab(Z)) do
    g:=Representative(c);
    if Size(g)<>4 or not IsElementaryAbelian(g) then continue; fi;
    au:=List(Filtered(Elements(g),j->j<>One(g)),inv);
    R:=List(au,a->diff(a,Y)); r:=List(R,rank);
    if 0 in r or Length(Set(r))<>1 then continue; fi;
    L:=Subgroup(Y,Concatenation(List(R,GeneratorsOfGroup)));
    S:=Subgroup(Y,Concatenation(List(au,a->GeneratorsOfGroup(diff(a,Z)))));
    if rank(L)<2 or rank(S)=0 then continue; fi;
    szs:=List(R,Size);
    if rank(L)=3 then
      if Length(Set(szs))=1 then Error("regular orders"); fi;
      nreg:=nreg+1; continue;
    fi;
    if proj(S)<>O or proj(L)<>O or not IsSubgroup(T,L) then Error("fixed plane"); fi;
    if Length(Set(szs))<>1 then continue; fi;
    sz:=szs[1];
    if r[1]=2 and sz<>4 then Error("rank two images"); fi;
    if r[1]=1 and sz=4 and Size(S)<>8 then Error("rank one restriction"); fi;
    if sz=2 and Size(L)<>4 then Error("rank one total image"); fi;
    if sz=2^r[1] and ForAny(au,a->Size(diff(a,T))<>1) then Error("plane lift"); fi;
    if r[1]=2 then
      n:=First(Elements(Z),d->not d in T);
      if Size(S)<>4 or Length(Set(au,a->n^-1*Image(a,n)))<>3 then Error("three values"); fi;
      if Number(R,H->H=S)=0 then Error("no line"); fi;
    fi;
    ns[2*(r[1]-1)+Size(L)/4]:=ns[2*(r[1]-1)+Size(L)/4]+1;
  od;
  ms:=[0,0,0]; cs:=0;
  for U in AllSubgroups(Y) do
    if Index(Y,U)<>4 or not IsSubgroup(U,B) then continue; fi;
    for c in ConjugacyClasses(stab(U)) do
      if 4 mod Order(Representative(c))<>0 then continue; fi;
      s:=inv(Representative(c)); X:=diff(s,Y); Q:=diff(s,U);
      if rank(X)<>1 or rank(Q)<>1 then continue; fi;
      if Size(Q)=8 then
        if AbelianInvariants(U)<>[4,4] or X<>Q or diff(s,Q)<>B then Error("order eight"); fi;
        ms[1]:=ms[1]+1;
      elif Size(Q)=4 and IsCyclic(U/Q) then
        k:=Intersection(Q,B);
        if Size(k)<>2 or ClosureGroup(diff(s,Q),FrattiniSubgroup(Q))<>k then Error("K image"); fi;
        if IsCyclic(Q) then ms[2]:=ms[2]+1; else ms[3]:=ms[3]+1; fi;
        for gen in Elements(U) do
          if gen^2 in Q then continue; fi;
          f:=gen^-1*Image(s,gen);
          if f in k or Size(Intersection(Group(gen),Q))<>1 then Error("direct factor"); fi;
          if IsElementaryAbelian(Q) and (gen^2 in k or Size(FrattiniSubgroup(U))<>2) then Error("doubles"); fi;
          cs:=cs+1;
        od;
      fi;
    od;
  od;
  Print("N actions: regular with unequal orders=",nreg," plane counts (rank,size)=(1,4),(1,8),(2,4),(2,8): ",ns,"\n");
  Print("M actions (all marked U, class representatives) Q8, cyclic Q4, elementary Q4: ",ms," generators=",cs,"\n");
end;;

RevisionGroups:=function(n)
  local G,N,F,K,R,C,g,t,a,w,ct,i,E,els;
  ct:=[0,0,0,0];
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i); C:=DerivedSubgroup(G); els:=Elements(G);
    R:=ClosureGroup(FrattiniSubgroup(C),CommutatorSubgroup(C,G));
    for N in MaximalSubgroups(G) do
      g:=First(els,x->not x in N and Order(x)=2);
      if g=fail then continue; fi;
      F:=DerivedSubgroup(N); K:=ClosureGroup(FrattiniSubgroup(F),CommutatorSubgroup(F,N));
      if IsElementaryAbelian(C/F) then
        E:=ClosureGroup(K,Concatenation(List(GeneratorsOfGroup(C),a->
          Concatenation([a^2],List(GeneratorsOfGroup(N),y->Comm(a,y))))));
        if E<>R then Error("pairing formula"); fi;
        ct[1]:=ct[1]+1;
      fi;
      for t in Elements(N) do
        a:=Comm(t,g); w:=Comm(t^2,g);
        if w<>a^t*a or Comm(a,t)^g<>Comm(a,t)^-1 then Error("inversion"); fi;
        ct[2]:=ct[2]+1;
        if t^4=One(G) then
          if (g*t^-2)^2<>w^-1 then Error("shifted square"); fi;
          ct[3]:=ct[3]+1;
          if Order(w)>2 then ct[4]:=ct[4]+1; fi;
        fi;
      od;
    od;
  od;
  Print("order ",n," pairing, inversion, shifted squares, shifts distinguishing inverse: ",ct,"\n");
end;;
RevisionInverse:=function()
  local r,g,b,t,G,N,w;
  r:=(1,2,3,4,5,6,7,8); g:=(2,8)(3,7)(4,6);
  b:=(1,9)(2,10)(3,11)(4,12)(5,13)(6,14)(7,15)(8,16);
  t:=r*g^b*b; G:=Group(t,g); N:=NormalClosure(G,Group(t)); w:=Comm(t^2,g);
  if [Size(G),Index(G,N),Order(g),Order(t),Order(w)]<>[256,2,2,4,4]
     or not w in DerivedSubgroup(N) or (g*t^-2)^2<>w^-1 or (g*t^-2)^2=w then
    Error("inverse control");
  fi;
  Print("Inverse control: order 256, [G:N]=2, w in N' of order 4, shifted square=w^-1, not w\n");
end;;
RevisionInverse();
RevisionActions();
for n in [16,32,64] do RevisionGroups(n); od;
Print("DONE revision\n");
QUIT;
