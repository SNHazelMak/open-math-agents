Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Loc2 := function(requireNormal)
  local n, I, ad, w, X, Y, put, k, i, j, v, d, b, weights,
        vars, eqs, rows, a, z, dim, checkD, action, equivariant,
        p, G, A, T, R, S, skew, scale, L, m, C, N, f, H,
        r, t, level, involutions, found, module;

  # Independent input: Gan/Omirov/Ruan, arXiv:2605.04602v2, (1),(2),(4),(6)
  # and remark after Prop. 2.5: L_{5,1/60}. Use y^4/60 in place of y^4
  # for integral constants even at 3 and 5. Rows act on the right.
  n := 41;
  I := IdentityMat(n);
  ad := List([1..n], i -> NullMat(n,n));
  put := function(i,j,k,c)
    if c <> 0 then
      ad[i][j][k] := c;
      ad[j][i][k] := -c;
    fi;
  end;
  # e,f,h,c, then the two chains (z is the common degree-two term).
  X := [[5,6],[9..11],[12..15],[20..24],[30..35]];
  Y := [[7,8],[9..11],[16..19],[25..29],[36..41]];
  put(1,2,3,1); put(3,1,1,2); put(3,2,2,-2);
  w := ShallowCopy(I);
  w[1] := -I[2]; w[2] := -I[1]; w[3] := -I[3];
  for v in Set(Concatenation(X,Y)) do
    k := Length(v)-1;
    for i in [0..k] do
      w[v[i+1]] := (-1)^i*I[v[k+1-i]];
      put(3,v[i+1],v[i+1],k-2*i);
      if i > 0 then put(1,v[i+1],v[i],i); fi;
      if i < k then put(2,v[i+1],v[i+2],k-i); fi;
    od;
  od;
  for v in [X,Y] do
    put(v[1][1],v[1][2],4,1);
    for j in [0,1] do
      for i in [0..2] do put(v[1][j+1],v[2][i+1],v[3][i+j+1],1); od;
      for i in [0..3] do
        d := 1;
        if v = Y then d := 60; fi;
        put(v[1][j+1],v[3][i+1],v[4][i+j+1],d);
      od;
      for i in [0..4] do put(v[1][j+1],X[4][i+1],v[5][i+j+1],1); od;
    od;
  od;
  for j in [0,1] do
    for i in [0,1] do put(X[1][j+1],Y[1][i+1],X[2][i+j+1],1); od;
    for i in [0..5] do
      if i <> 5*j then
        put(X[1][j+1],Y[5][i+1],Y[4][i+j],i-5*j);
        put(Y[1][j+1],X[5][i+1],Y[4][i+j],5*j-i);
      fi;
    od;
  od;
  for j in [0..2] do
    for i in [0..3] do put(X[2][j+1],X[3][i+1],Y[5][i+j+1],-1); od;
  od;
  for k in [2,3] do
    for j in [0..k] do
      for i in [0..6-k] do
        d := (-1)^k*(i*k-j*(6-k));
        if d <> 0 then put(X[k][j+1],X[6-k][i+1],Y[4][i+j],d); fi;
      od;
    od;
  od;

  # Test Jacobi and the dimension gap behind the limit, not a spurious
  # finite-level smallness bound. Nonzero h-weights of Der are inner:
  # [ad h,B]=-ad(Bh). Solve the remaining weight-zero equations over Q.
  if RankMat(List(ad,Flat)) <> n-1 then ScreenFail("centre dimension"); fi;
  weights := DiagonalOfMat(ad[3]);
  vars := NullMat(n,n);
  dim := 0;
  for i in [1..n] do
    for j in [1..n] do
      if weights[i] = weights[j] then dim := dim+1; vars[i][j] := dim; fi;
    od;
  od;
  eqs := [];
  for i in [1..n] do
    for j in [i+1..n] do
      b := ad[i][j];
      for k in [j+1..n] do
        if ad[i][j]*ad[k] + ad[j][k]*ad[i] + ad[k][i]*ad[j] <> 0*I[1] then
          ScreenFail("Jacobi");
        fi;
      od;
      rows := NullMat(n,dim);
      for k in [1..n] do
        for a in [1..n] do
          z := vars[k][a];
          if z > 0 then rows[a][z] := rows[a][z]+b[k]; fi;
          z := vars[i][a];
          if z > 0 then rows[k][z] := rows[k][z]+ad[j][a][k]; fi;
          z := vars[j][a];
          if z > 0 then rows[k][z] := rows[k][z]-ad[i][a][k]; fi;
        od;
      od;
      Append(eqs,Filtered(rows,row -> not IsZero(row)));
    od;
  od;
  dim := dim-RankMat(eqs)+Number(weights,x -> x<>0);
  Print("dim Der = ",dim," / ",n,"\n");
  if dim <> n-1 then ScreenFail("derivation dimension gap"); fi;

  equivariant := function(L,T,m)
    local i, j, B;
    for i in [1..n] do
      B := NullMat(n,n);
      for j in [1..n] do
        if T[i][j] <> 0 then B := B+T[i][j]*L[j]; fi;
      od;
      if ForAny(Flat(L[i]*T-T*B),x -> x mod m <> 0) then return false; fi;
    od;
    return true;
  end;
  if not equivariant(ad,w,1+Maximum(List(Flat(ad),AbsInt))*2)
     or w^4 <> I or w^2 = I then ScreenFail("Weyl lift"); fi;

  # Faithful permutation action on the union of the basis orbits. This
  # avoids enumerating either a group of order p^123 or all of GL(41,p).
  action := function(m,gens)
    local points, i, mat, y;
    points := ShallowCopy(I);
    i := 1;
    while i <= Length(points) do
      for mat in gens do
        y := List(points[i]*mat,x -> x mod m);
        if not y in points then Add(points,y); fi;
      od;
      i := i+1;
    od;
    return List(gens,mat -> PermList(List(points,
      v -> Position(points,List(v*mat,x -> x mod m)))));
  end;
  checkD := function(D,p)
    local depth;
    for depth in [1..3] do
      if Size(D) <> 2*p or Size(Center(D)) <> 1
         or IdGroup(D) <> IdGroup(DihedralGroup(2*p)) then
        ScreenFail(Concatenation("dihedral witness p=",String(p)));
      fi;
      # Restrict conjugations of the ambient iterate to its subgroup D.
      # Faithfulness on this subset alone detects any loss in the lift.
      if depth < 3 then D := Action(D,AsList(D),OnPoints); fi;
    od;
  end;
  for p in [3,5,7,11] do
    G := ElementaryAbelianGroup(p^n);
    A := GL(n,p);  # full automorphism group of the actual first quotient
    # Elementary shear from the trivial line into an odd-weight summand.
    R := I+List([1..n],i -> I[i][4]*I[6]);
    if not (w*One(GF(p)) in A and R*One(GF(p)) in A) then
      ScreenFail("first layer membership");
    fi;
    S := action(p,[w,R]);
    if Order(S[1]) <> 4 then ScreenFail("first layer order"); fi;
    checkD(Group(S[1]^2,S[2]),p);
    Print("p=",p," first layer floor(log_p ratio)=",
          LogInt(QuoInt(Size(A),Size(G)),p),"\n");
    # If a D were normal, its characteristic rotation C_p would be
    # normal too. Its nonzero proper fixed space would be GL-invariant.
    module := GModuleByMats(GeneratorsOfGroup(A),GF(p));
    if requireNormal and MTX.IsIrreducible(module) then
      ScreenFail("irreducible first layer: no normal rotation C_p");
    fi;

    # Actual third power quotients: p^2 L, or p^3 L with x1 replaced
    # by p*x1. The latter admits w^2 but not w. Brackets land in p^2,
    # so BCH mod p^3 is x+y+[x,y]/2, including at 3. Ad(x2) yields
    # the inner rotation. Verify both maps on the whole bracket table.
    for skew in [0,1] do
      m := p^3;
      scale := List([1..n],i -> p^(2+skew));
      scale[5] := scale[5]*p^skew;
      L := List([1..n],i -> List([1..n],j -> List([1..n],
          k -> ad[i][j][k]*scale[i]*scale[j]/scale[k])));
      if not ForAll(Flat(L),x -> IsInt(x) and x mod p^2=0) then
        ScreenFail("lattice not powerful");
      fi;
      T := w^(1+skew);
      R := I+L[6];
      if not equivariant(L,T,m) or not equivariant(L,R,m) then
        ScreenFail("BCH automorphism");
      fi;
      S := action(m,[T,R]);
      if Order(S[1]) <> 4/(1+skew) or Order(S[2]) <> p then
        ScreenFail("third layer orders");
      fi;
      checkD(Group(S[1]^(2-skew),S[2]),p);
    od;
  od;

  # Independent full AutSucc towers for small invariant sections, not
  # estimates of the full Sato group. In the third quotient take <h,x2>
  # modulo <h^p>; in the first take the standard two-dimensional summand.
  for p in [3,5] do
    C := CyclicGroup(p); N := CyclicGroup(p^3);
    f := GroupHomomorphismByImages(N,N,[N.1],[N.1^(1+p^2)]);
    H := SemidirectProduct(C,GroupHomomorphismByImages(C,Group(f),[C.1],[f]),N);
    for G in [ElementaryAbelianGroup(p^2),SmallGroup(IdGroup(H))] do
      A := G;
      for level in [1..3] do
        A := AutSucc(A);
        Print("section ",IdGroup(G)," level ",level," size ",Size(A),"\n");
        if IsomorphismGroups(A,G) <> fail then ScreenFail("return"); fi;
        if level=1 and IsAbelian(G) and not ForAny(A,x -> Order(x)=4) then
          ScreenFail("order four on standard summand");
        fi;
        involutions := Filtered(AsList(A),x -> Order(x)=2);
        found := false;
        # Every rotation can be conjugated into this fixed Sylow group.
        for r in SylowSubgroup(A,p) do
          if Order(r)=p then
            t := First(involutions,x -> r^x=r^-1);
            if t <> fail then
              checkD(Group(r,t),p);
              found := true;
              break;
            fi;
          fi;
        od;
        if not found then ScreenFail("no inverted p-element in tower"); fi;
      od;
    od;
  od;
end;;
Loc2(false);
ScreenPass();
