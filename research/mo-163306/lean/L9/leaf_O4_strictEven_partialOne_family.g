SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

L9Family := function()
  local cnt,check,n,V,E,I,g,h,a,b,i,j,k,G,H,t,random;
  cnt := List([1..9],i->0);
  check := function(G,V)
    local I,fix,diff,sub,half,maximal,J,K,H,S,P,U,g,w,
          maxG,maxS,over,idx;
    I:=One(G);
    fix:=function(K)
      local mat;
      mat:=Concatenation(List(Elements(K),g->TransposedMat(g-I)));
      return Subspace(V,NullspaceMat(TransposedMat(mat)));
    end;
    diff:=function(U,K)
      return Subspace(V,Concatenation(List(Elements(K),g->BasisVectors(Basis(U))*(g-I))));
    end;
    sub:=AllSubgroups(G);
    idx:=K->2^(Dimension(V)-Dimension(fix(K)));
    if ForAny(sub,K->Size(K)>1 and idx(K)<2*Size(K)) then return; fi;
    cnt[1]:=cnt[1]+1;
    half:=Filtered(sub,K->idx(K)=2*Size(K));
    maximal:=L->Filtered(L,H->not ForAny(L,K->H<>K and IsSubset(K,H)));
    maxG:=maximal(half);
    for H in maxG do
      for K in Difference(maxG,[H]) do
        cnt[2]:=cnt[2]+1;
        if Size(Intersection(H,K))<>1 or Size(ClosureGroup(H,K))<>Size(H)*Size(K)
            or fix(H)+fix(K)<>V then Error("maximal pair"); fi;
      od;
    od;
    for S in MaximalSubgroups(G) do
      if Dimension(fix(S))<>Dimension(fix(G))+1 then continue; fi;
      cnt[3]:=cnt[3]+1;
      w:=First(Elements(fix(S)),x->not x in fix(G));
      maxS:=maximal(Filtered(half,K->IsSubset(S,K)));
      for H in maxS do
        over:=Filtered(maxG,K->IsSubset(K,H));
        if Length(over)<>1 or Intersection(over[1],S)<>H then Error("extension"); fi;
        K:=over[1];
        if H=K then
          cnt[4]:=cnt[4]+1;
        else
          cnt[5]:=cnt[5]+1;
          if fix(K)+Subspace(V,[w])<>fix(H) or diff(fix(K),G)<>diff(fix(H),S)
              then Error("exterior commutator"); fi;
        fi;
      od;
      for K in maxG do
        H:=Intersection(K,S);
        if Size(H)=1 then
          cnt[6]:=cnt[6]+1;
          if Size(K)<>2 then Error("small exception"); fi;
        elif not H in maxS then Error("converse"); fi;
      od;
      for P in Filtered(maxG,K->IsNormal(G,K) and not IsSubset(S,K) and Size(K)>=4) do
        U:=fix(P); J:=diff(U,G);
        if J<>diff(U,S) then Error("normal projection"); fi;
        for K in Difference(maxG,[P]) do
          if not IsSubset(J,diff(V,K)) then Error("image not contained"); fi;
          if IsSubset(S,K) then continue; fi;
          cnt[7]:=cnt[7]+1;
          g:=First(Elements(K),x->not x in S);
          if not w*(g-I) in J then Error("missing exterior direction"); fi;
          if Size(K)>=Size(P) then cnt[8]:=cnt[8]+1; fi;
          if Size(K)>=Size(P) and IsNormal(G,K) then
            H:=Intersection(S,K);
            if not IsNormal(S,H) or
                2^(Dimension(U)-Dimension(Intersection(U,fix(H))))<>2*Size(H) or
                2^(Dimension(U)-Dimension(Intersection(U,fix(K))))<>2*Size(K) or
                diff(Intersection(U,fix(H)),K)<>Subspace(V,[w*(g-I)])
                then Error("normal jump"); fi;
            cnt[9]:=cnt[9]+1;
          fi;
        od;
      od;
    od;
  end;
  # Two independent halves; the diagonal hyperplane cuts both at once.
  for k in [0..2] do
    n:=10-k; V:=GF(2)^n; I:=IdentityMat(n,GF(2)); E:=Basis(V);
    a:=MutableCopyMat(I); b:=MutableCopyMat(I);
    a[2]:=E[2]+E[7]; a[3]:=E[3]+E[8];
    b[1]:=E[1]+E[7]; b[2]:=E[2]+E[8];
    g:=MutableCopyMat(I); h:=MutableCopyMat(I);
    g[5]:=E[5]+E[n-1]; g[6]:=E[6]+E[n];
    h[4]:=E[4]+E[7]; h[5]:=E[5]+E[n];
    check(Group(a,b,g,h),V);
    check(Group(a,b,g),V);
  od;
  random:=RandomSource(IsMersenneTwister,98476);
  for n in [4..7] do
    V:=GF(2)^n; I:=IdentityMat(n,GF(2));
    for t in [1..24] do
      H:=[];
      for k in [1..2] do
        g:=MutableCopyMat(I);
        for i in [1..n-1] do
          for j in [i+1..n] do
            g[i][j]:=Random(random,[0,1])*One(GF(2));
          od;
        od;
        Add(H,g);
      od;
      G:=Group(H);
      if Size(G)>=4 and Size(G)<=2^(n-2) then check(G,V); fi;
    od;
  od;
  Print("half family [strict, pairs, restrictions, interior, extended, exceptional, competing, large, large normal]=",cnt,"\n");
end;;
L9Boundary:=function()
  local n,V,E,I,G,A,B,x,y,counts,m,halves,
        image,fix,U,W,i,z,K,L,F,P,H,T;
  counts:=[0,0,0];
  for m in [2,3] do
    n:=2*(m+1)+2; V:=GF(2)^n; E:=Basis(V); I:=IdentityMat(n,GF(2));
    image:={U,H}->Subspace(V,Concatenation(List(Elements(H),x->BasisVectors(Basis(U))*(x-I))));
    fix:=H->Subspace(V,NullspaceMat(TransposedMat(
                Concatenation(List(Elements(H),x->TransposedMat(x-I))))));
    A:=[]; B:=[];
    for i in [1..m] do
      x:=MutableCopyMat(I); y:=MutableCopyMat(I);
      x[i]:=E[i]+E[n-1]; x[i+1]:=E[i+1]+E[n];
      y[i+m+1]:=E[i+m+1]+E[n-1]; y[i+m+2]:=E[i+m+2]+E[n];
      Add(A,x); Add(B,y);
    od;
    G:=Group(Concatenation(A,B)); P:=Group(A); K:=Group(B);
    U:=fix(P); W:=fix(K); F:=image(V,P);
    T:=Group(List([1..m],i->A[i]*B[i]));
    halves:=Filtered(MaximalSubgroups(T),H->Dimension(V)-Dimension(fix(H))=m);
    for H in halves do
      if image(U,H)<>image(V,H) or image(W,H)<>image(V,H) then Error("diagonal image"); fi;
      counts[1]:=counts[1]+1;
      for L in Difference(halves,[H]) do
        if ClosureGroup(ClosureGroup(P,H),L)<>G then Error("projections"); fi;
        if not IsSubset(F,image(U,G)) then Error("intersection"); fi;
        counts[2]:=counts[2]+1;
      od;
    od;
    for H in MaximalSubgroups(K) do
      if Dimension(Intersection(fix(H),U))<>Dimension(fix(G))+1 then continue; fi;
      z:=image(Intersection(fix(H),U),G);
      if Dimension(z)<>1 then Error("one direction"); fi;
      counts[3]:=counts[3]+1;
    od;
  od;
  Print("boundary [diagonal halves, generating pairs, unique directions]=",counts,"\n");
end;;
L9Saturation:=function()
  local n,i,G,A,Q,sub,defect,closed,stages,counts,possible,chosen,h,H,T,K,L,
        eligible,least,strict,slot,steps,idx,j,start,k;
  counts:=[0,0,0,0,0,0]; start:=Runtime();
  for n in [8,16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>50000 then break; fi;
      G:=SmallGroup(n,i); if IsAbelian(G) then continue; fi;
      for A in Filtered(NormalSubgroups(G),x->IsAbelian(x) and Size(x)>=4) do
        if Runtime()-start>50000 then break; fi;
        sub:=Filtered(AllSubgroups(G),H->IsSubset(H,A));
        defect:=List(sub,H->LogInt(Index(A,Centralizer(A,H)),2)-LogInt(Index(H,A),2));
        idx:=[1..Length(sub)]; k:=Position(sub,G);
        for h in [2,4,8] do
          closed:=function(j,m)
            return ForAll(idx,l->j=l or not IsSubset(sub[m],sub[l]) or
                 not IsSubset(sub[l],sub[j]) or (defect[l]>defect[j] and
                 (Index(sub[l],sub[j])<h or defect[l]>defect[j]+1)));
          end;
          possible:=Filtered(idx,j->closed(j,k));
          T:=Intersection(List(possible,j->sub[j]));
          if not Position(sub,T) in possible then Error("intersection"); fi;
          counts[1]:=counts[1]+1;
          if Length(possible)>1 then counts[2]:=counts[2]+1; fi;
          for j in idx do
            H:=sub[j];
            if Index(G,H)<>2 then continue; fi;
            eligible:=Filtered(idx,l->IsSubset(H,sub[l]) and closed(l,j));
            L:=Intersection(List(eligible,l->sub[l]));
            if not IsSubset(T,L) or (IsSubset(H,T) and L<>T) then Error("restriction"); fi;
            counts[3]:=counts[3]+1;
            if T<>L then counts[4]:=counts[4]+1; fi;
          od;
          if ForAll(idx,j->sub[j]=A or defect[j]>=1) then
            for j in Filtered(idx,l->defect[l]=1 and Index(sub[l],A)>=h) do
              counts[5]:=counts[5]+1;
              if not IsSubset(T,sub[j]) then Error("absorption"); fi;
            od;
          fi;
          if T=G then
            for j in idx do
              if defect[k]>defect[j] then
                counts[6]:=counts[6]+1;
                if h^(defect[k]-defect[j])>Index(G,sub[j]) then Error("growth"); fi;
              fi;
            od;
          fi;
        od;
      od;
    od;
  od;
  Print("saturation [families, proper, restrictions, steps, absorbed, growth]=",counts,"\n");
end;;
L9Family();;
L9Boundary();;
L9Saturation();;
QUIT;
