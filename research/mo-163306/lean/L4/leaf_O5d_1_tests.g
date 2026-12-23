SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# All subgroups, so the computed tops, duals and interval lengths use no CD lemma.
O5CD := function(X,sub)
  local weights,m,L,H,K,len,B,E,J;
  weights:=List(sub,B->Size(B)*Size(Centralizer(X,B)));
  m:=Maximum(weights);
  L:=sub{Positions(weights,m)};
  H:=First(L,B->ForAll(L,E->IsSubset(B,E)));
  K:=First(L,B->ForAll(L,E->IsSubset(E,B)));
  Assert(0,H<>fail and K<>fail and Centralizer(X,H)=K and IsSubset(K,Centre(X)));
  for B in L do
    E:=Centralizer(X,B);
    Assert(0,E in L and Centralizer(X,E)=B);
    for J in L do
      Assert(0,Intersection(B,J) in L and ClosureGroup(B,J) in L);
      Assert(0,Size(ClosureGroup(B,J))*Size(Intersection(B,J))=Size(B)*Size(J));
    od;
  od;
  len:=function(U,V)
    local ll,d,i;
    ll:=Filtered(L,J->IsSubset(V,J) and IsSubset(J,U));
    SortBy(ll,Size);
    d:=[0];
    for i in [2..Length(ll)] do
      d[i]:=1+Maximum(d{Filtered([1..i-1],j->IsSubset(ll[i],ll[j]))});
    od;
    return Last(d);
  end;
  return rec(m:=m,L:=L,H:=H,K:=K,len:=len);
end;;

O5B := X->Subgroup(X,Filtered(Elements(Centre(X)),z->z^2=One(X)));;

O5Local := function(n,ids)
  local i,X,sub,t,H,D,u,A,C,S,W,B,E,F,J,L,lines,counts;
  counts:=[0,0,0,0,0,0,0,0,0,0,0];
  for i in ids do
    X:=SmallGroup(n,i);
    if IsAbelian(X) then continue; fi;
    sub:=AllSubgroups(X);
    t:=O5CD(X,sub); H:=t.H;
    counts[1]:=counts[1]+1;
    for D in Filtered(sub,B->IsNormal(X,B) and Index(X,B) in [2,4]) do
      u:=O5CD(D,Filtered(sub,B->IsSubset(D,B))); A:=u.H; C:=u.K;
      S:=O5B(D);
      if IsSubset(A,H) then
        counts[2]:=counts[2]+1;
        Assert(0,t.m=u.m and H=A and O5B(X)=Intersection(S,Centralizer(X,X)));
        if Index(X,D)=2 and Index(S,Intersection(S,Centre(X)))=2 then
          counts[3]:=counts[3]+1;
        fi;
      fi;
      if t.m=u.m then
        counts[4]:=counts[4]+1;
        Assert(0,Centralizer(X,A)=C and Centralizer(X,C)=A);
        Assert(0,Set(u.L)=Set(Filtered(t.L,B->IsSubset(A,B) and IsSubset(B,C))));
        Assert(0,t.len(t.K,H)=2*t.len(A,H)+u.len(C,A));
        if Index(H,A)=4 and t.len(A,H)=1 then counts[5]:=counts[5]+1; fi;
      fi;
      if Index(X,D)<>4 or IsCyclic(X/D) then continue; fi;
      lines:=Filtered(sub,B->Index(X,B)=2 and IsSubset(B,D));
      if Index(S,Intersection(S,Centre(X)))<4 or
         ForAny(lines,L->IsSubset(Centralizer(X,L),S)) then continue; fi;
      counts[6]:=counts[6]+1;
      Assert(0,t.m=u.m);
      for B in t.L do
        E:=Centralizer(X,B); F:=ClosureGroup(Intersection(B,D),S);
        J:=ClosureGroup(Intersection(E,D),S);
        Assert(0,IsSubset(Centralizer(D,F),J) and Size(F)*Size(J)=t.m);
        Assert(0,Index(S,Intersection(S,E))>=Index(B,Intersection(D,B)));
        if not IsSubset(D,B) then counts[7]:=counts[7]+1; fi;
      od;
      if ClosureGroup(D,H)<>X then continue; fi;
      counts[8]:=counts[8]+1;
      Assert(0,Intersection(H,D)=A and ClosureGroup(t.K,S)=C);
      Assert(0,IsSubset(A,CommutatorSubgroup(D,H)) and IsSubset(A,FrattiniSubgroup(H)));
      if t.len(A,H)=1 then
        counts[9]:=counts[9]+1;
        # Rank-one W inside the elementary centre of D, not a claimed kernel.
        for W in Filtered(sub,B->IsSubset(S,B) and IsNormal(X,B)) do
          if ForAll(lines,L->Index(W,Intersection(W,Centralizer(X,L)))=2) then
            counts[10]:=counts[10]+1;
            Assert(0,Index(W,Intersection(W,Centre(X)))>=2);
          fi;
        od;
      else
        B:=First(t.L,F->F<>A and F<>H and IsSubset(F,A));
        E:=Centralizer(X,B); L:=ClosureGroup(D,B);
        Assert(0,L in lines and IsSubset(C,E) and not IsSubset(D,B));
        Assert(0,Size(B)*Size(Centralizer(L,B))=t.m);
        counts[11]:=counts[11]+1;
      fi;
    od;
  od;
  Print(n,": ",counts,"\n");
end;;
Print("groups, H_X<=H_D, rank-one index-two cases, intervals, covers of index 4, replacements, exterior optimal pairs, planes, plane covers, W controls, intermediate pairs\n");
for o5n in [8,16,32] do O5Local(o5n,[1..NrSmallGroups(o5n)]); od;
O5Local(64,[242]); # UT(3,4): nonsplit CD interval of index 4.

# Exercise the correction with k>1 using a proper elementary central seed.
O5Late := function(k)
  local P,g,a,b,u,x,A,D,M,N,f,H,i,s,e,I,y,Y,corrections;
  P:=DirectProduct(AbelianGroup(IsPcGroup,[4,4]),ElementaryAbelianGroup(IsPcGroup,2^(k+1)));
  g:=List(MinimalGeneratingSet(Source(Embedding(P,1))),x->Image(Embedding(P,1),x));
  a:=First(g,x->Order(x)=4); b:=First(g,x->Order(x)=4 and x<>a);
  u:=List(GeneratorsOfGroup(Source(Embedding(P,2))),x->Image(Embedding(P,2),x));
  Assert(0,Length(u)=k+1);
  A:=Subgroup(P,Concatenation([a^2],u{[1..k-1]}));
  D:=ClosureGroup(A,u[k]);
  M:=Subgroup(P,Concatenation([a],u));
  N:=ClosureGroup(D,b);
  f:=GroupHomomorphismByImages(M,N,Concatenation([a],u),
       Concatenation([b],u{[2..k-1]},[a^2,u[k],u[1]]));
  Assert(0,f<>fail and IsBijective(f) and Intersection(M,N)=D);
  H:=ClosureGroup(A,Image(f,A));
  Assert(0,Intersection(PreImage(f,H),D)=A and IsCyclic(N/D) and Index(N,D)=4);
  s:=[u[1]];
  for i in [1..k] do
    Assert(0,Last(s) in A);
    Add(s,Image(f,Last(s)));
  od;
  e:=Last(s); Assert(0,not e in D and e^2=One(P) and e in H);
  I:=Filtered(Elements(D),x->x^2=One(P) and ForAll(s{[1..k]},z->x*z=z*x));
  corrections:=0;
  for x in I do
    y:=Image(f,x);
    if not y in D then y:=y*e; corrections:=corrections+1; fi;
    Assert(0,y in I and RightCoset(H,y)=RightCoset(H,Image(f,x)));
  od;
  Assert(0,Length(Set(I,x->RightCoset(A,x)))=Length(Set(I,x->RightCoset(H,Image(f,x)))));
  Assert(0,Length(Set(I,x->RightCoset(A,x)))=Length(Set(I,x->RightCoset(H,x))));
  Y:=Subgroup(D,I);
  Assert(0,IsSubset(ClosureGroup(Y,H),Image(f,Y)));
  Assert(0,Index(Y,Intersection(Y,A))=Index(Image(f,Y),Intersection(Image(f,Y),H)));
  Assert(0,Intersection(Y,H)=Intersection(Y,A));
  Print("late k=",k,", corrections=",corrections,"\n");
end;;
for o5n in [2..4] do O5Late(o5n); od;
QUIT;
