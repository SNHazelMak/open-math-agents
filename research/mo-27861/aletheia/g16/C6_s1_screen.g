Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

C6AllEqual := false;;

# Row vectors encode the two cyclic factors; the second is trivial for b=0.
# With a>b the diagonal entries of an automorphism must be odd. Elementary
# shears and unit scalings generate by elimination (the units use -1 and 5).
C6Actions := function(m,l,c)
    local red, I, d, generators, conjugators, index, marked, reps, u, v,
          w, x, A, B, orbit, h, T, i;
    red := M -> List(M,r->[r[1] mod m,r[2] mod l]);
    I := red(IdentityMat(2));
    d := m/l;
    generators := List([[[1,1],[0,1]],[[1,0],[d,1]],
                        [[-1,0],[0,1]],[[5,0],[0,1]],
                        [[1,0],[0,-1]],[[1,0],[0,5]]],red);
    conjugators := List(generators,h->[h,red(h^(m-1))]);
    index := M -> 1+M[1][1]+m*(M[1][2]+l*(M[2][1]/d+l*M[2][2]));
    marked := BlistList([1..m*l^3],[]);
    reps := [];
    for u in [1,3..m-1] do
      for v in [0..l-1] do
        for w in [0..l-1] do
          for x in Filtered([0..l-1],i->l=1 or IsOddInt(i)) do
            A := [[u,v],[w*d,x]];
            if marked[index(A)] then continue; fi;
            T := A;
            for i in [1..c] do T := red(T*T); od;
            if T <> I then continue; fi;
            Add(reps,A);
            marked[index(A)] := true;
            orbit := [A];
            for B in orbit do
              for h in conjugators do
                T := red(h[1]*B*h[2]);
                if not marked[index(T)] then
                  marked[index(T)] := true;
                  Add(orbit,T);
                fi;
              od;
            od;
          od;
        od;
      od;
    od;
    return reps;
end;;

# Replacing a quotient lift by a kernel translate changes its q-th power
# by the norm. Keep one fixed point per coset of the norm image.
C6Twists := function(m,l,c,A)
    local reduce, K, N, T, i, norms, covered, reps, z, y, pos;
    reduce := r->[r[1] mod m,r[2] mod l];
    K := Cartesian([0..m-1],[0..l-1]);
    N := IdentityMat(2);
    T := A;
    for i in [1..c] do
        N := List(N+N*T,reduce);
        T := List(T*T,reduce);
    od;
    norms := Set(List(K,r->reduce(r*N)));
    covered := BlistList([1..m*l],[]);
    pos := r->1+r[1]+m*r[2];
    reps := [];
    for z in K do
        if not covered[pos(z)] and reduce(z*A)=z then
            Add(reps,z);
            for y in norms do covered[pos(reduce(z+y))] := true; od;
        fi;
    od;
    return reps;
end;;

# Construct actual GAP groups, with prime relative orders. Generator blocks
# list successive squares of the quotient lift and of the kernel generators.
C6Group := function(a,b,c,A,z)
    local n,F,g,col,word,i,j,T,r,base;
    n := a+b+c;
    F := FreeGroup(n);
    g := GeneratorsOfGroup(F);
    col := SingleCollector(F,List(g,i->2));
    word := function(v)
        local w,k;
        w := One(F);
        for k in [1..a] do
            if IsOddInt(QuoInt(v[1],2^(k-1))) then w := w*g[c+k]; fi;
        od;
        for k in [1..b] do
            if IsOddInt(QuoInt(v[2],2^(k-1))) then w := w*g[c+a+k]; fi;
        od;
        return w;
    end;
    for j in Difference([1..n],[c,c+a,n]) do SetPower(col,j,g[j+1]); od;
    SetPower(col,c,word(z));
    T := A;
    for i in [1..c] do
        for j in [c+1..n] do
            if j<=c+a then r := 1; base := c+1;
            else r := 2; base := c+a+1; fi;
            SetConjugate(col,j,i,word(2^(j-base)*T[r]));
        od;
        T := List(T*T,r->[r[1] mod 2^a,r[2] mod 2^b]);
    od;
    return GroupByRws(col);
end;;

C6Run := function()
    local total,eligible,checked,n,c,b,a,A,z,P,Z,g,K,seen,kind,ord;
    total := 0; eligible := 0; checked := 0;
    for n in [9..12] do
      for c in [1..4] do
        for b in [0..3] do
          if b>0 and c>2 then continue; fi;
          a := n-b-c;
          seen := [];
          for A in C6Actions(2^a,2^b,c) do
            for z in C6Twists(2^a,2^b,c,A) do
              P := C6Group(a,b,c,A,z);
              if Size(P)<>2^n then ScreenFail("extension order"); fi;
              total := total+1;
              Z := Center(P);
              if NilpotencyClassOfGroup(P)<3 or Exponent(Z)<4 or Index(P,Z)<16 then
                  continue;
              fi;
              eligible := eligible+1;
              # Check both zero and nonzero lift powers in each stratum.
              kind := z=[0,0];
              if not kind in seen then
                  Add(seen,kind);
                  g := GeneratorsOfGroup(P);
                  K := Subgroup(P,g{[c+1..n]});
                  if not IsNormal(P,K) or not IsAbelian(K) or
                     SortedList(AbelianInvariants(K))<>Filtered([2^b,2^a],i->i>1)
                     or Index(P,K)<>2^c or not IsCyclic(P/K) then
                      ScreenFail("kernel or quotient");
                  fi;
                  ord := Size(AutSucc(P));
                  checked := checked+1;
                  if (ord=Size(P))<>C6AllEqual then
                      Print("a,b,c,action,twist,|P|,|Aut P| = ",[a,b,c,A,z,Size(P),ord],"\n");
                      ScreenFail("automorphism order");
                  fi;
              fi;
            od;
          od;
        od;
      od;
      Print("Through order ",2^n,": ",[total,eligible,checked],"\n");
    od;
    if total<>3134 or eligible<>1158 then ScreenFail("presentation census"); fi;
    if checked=0 then ScreenFail("no eligible groups tested"); fi;
    ScreenPass();
end;;
C6Run();
