SizeScreen([3000,24]);;
# Enumerate the table of Lemma 11 after h^2 and its E-pairings vanish.
# Vectors are rows.  In the moving case choose basis x with D_x|Z = 0.
Regular11:=function(n,moving)
  local V,Z,B,k,a,b,els,M,N,f,g,w,h,z,r,s,p,q,v,
        planes,ct,dims,pre,sets,rad,fg;
  k:=GF(2); V:=k^n; B:=BasisVectors(CanonicalBasis(V));
  Z:=Filtered(Elements(V),v->IsZero(v[n])); els:=Elements(V);
  ct:=[0,0,0,0]; pre:=0;
  for a in Z do for b in Z do
    M:=NullMat(n,n,k); N:=NullMat(n,n,k);
    if moving then N[2]:=B[1]; fi;
    M[n]:=a; N[n]:=b;
    if not IsZero(M*M) or not IsZero(N*N) or M*N<>N*M then continue; fi;
    sets:=Filtered(Z,v->IsZero(v*M) and IsZero(v*N));
    for f in els do for g in els do
      if not IsZero(f*M) or not IsZero(g*N) or f*N<>g*M then continue; fi;
      for z in els do
        r:=z*M; s:=z*N;
        if not r in sets or not s in sets then continue; fi;
        for w in sets do
          h:=w+f*N;
          if not h in sets or RankMat([f,g,z,r,s,w,h])<>n then continue; fi;
          pre:=pre+1;
          fg:=f in Z and g in Z;
          if fg then
            if moving or w<>h then Error("lambda zero"); fi;
            ct[1]:=ct[1]+1; continue;
          fi;
          if not moving then
            if not IsZero(M) or not IsZero(N) or w<>h then Error("trivial Z action"); fi;
            if IsZero(w) then continue; fi;
          fi;
          for p in sets do for q in sets do
            planes:=[[f,w,h,r,p],[g,w,h,s,q],[f+g,w,h,r+s,p+q+w]];
            dims:=List(planes,RankMat);
            if Length(Set(dims))<>1 then continue; fi;
            if n<>3 or dims<>[2,2,2] or ForAny(Combinations(planes,2),pair->RankMat(Concatenation(pair))<>3) then Error("three planes"); fi;
            if moving then
              if not f in Z or g in Z or IsZero(w+h) or RankMat(Concatenation(M,N,[w+h]))<>1 then Error("moving"); fi;
              rad:=w+h;
            else rad:=w; fi;
            if RankMat([f,g,rad])<>3 then Error("pencil quotient"); fi;
            for v in Filtered(els,t->not IsZero(t) and IsZero(t*rad)) do
              if Number([f,g,f+g],t->IsZero(t*v))<>1 then Error("last line"); fi;
              ct[4]:=ct[4]+1;
            od;
            ct[3]:=ct[3]+1;
          od; od;
          ct[2]:=ct[2]+1;
        od;
      od;
    od; od;
  od; od;
  Print("m=",n," moving=",moving," spanning tables=",pre," [lambda zero, lambda nonzero after rank filter, equal decorated planes, functional tests]=",ct,"\n");
end;;
Four11:=function()
  local k,forms,matrix,v,w,F,G,S,A,Y,c,p,T;
  k:=GF(2);
  matrix:=function(v)
    local A,i,j,h;
    A:=NullMat(4,4,k); h:=0;
    for i in [1..3] do for j in [i+1..4] do h:=h+1; A[i][j]:=v[h]; od; od;
    return A+TransposedMat(A);
  end;
  forms:=Filtered(List(Elements(k^6),matrix),a->RankMat(a)=2);
  c:=0;
  for F in forms do for G in forms do
    if F=G or RankMat(F+G)<>2 then continue; fi;
    if RankMat(Concatenation(F,G))<>3 then Error("common radical"); fi;
    c:=c+1;
  od; od;
  Y:=AbelianGroup(IsPcGroup,[4,4,2,2]); A:=FrattiniSubgroup(Y); T:=Omega(Y,2,1); p:=0;
  for S in AllSubgroups(Y) do
    if Size(S)<>4 or not IsElementaryAbelian(S) or Size(Intersection(A,S))<>1 then continue; fi;
    if ClosureGroup(A,S)<>T then Error("projected plane"); fi;
    for v in Elements(S) do for w in Elements(A) do
      if Order(v*w)>2 then Error("radical lift"); fi; p:=p+1;
    od; od;
  od;
  Print("4-space ordered scalar pairs=",c," radical lifts=",p,"\n");
end;;
Regular11(2,false);
Regular11(3,false);
Regular11(3,true);
Four11();
Print("DONE regular\n");
QUIT;
