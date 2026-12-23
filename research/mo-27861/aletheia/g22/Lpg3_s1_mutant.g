Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Every subgroup of an elementary abelian group passes the lattice filter.
# Every elementary abelian p-subgroup of Aut(G) lies in a conjugate of T.
LpgRank := function(T,p)
    local lat, reps;
    lat := LatticeByCyclicExtension(T,IsElementaryAbelian,true);
    reps := List(ConjugacyClassesSubgroups(lat),Representative);
    return LogInt(Maximum(List(reps,Size)),p);
end;;

# Build a basis of shifts, checking that each assignment really defines an
# automorphism. Use faithful permutations on G to measure generated groups.
LpgShifts := function(g,soc,h,pts,id)
    local q,v,b,gens,perms,y,i,images,f,shift;
    q := NaturalHomomorphismByNormalSubgroup(g,h);
    v := Image(q);
    b := MinimalGeneratingSet(v);
    gens := MinimalGeneratingSet(g);
    perms := [];
    for y in MinimalGeneratingSet(soc) do
        for i in [1..Length(b)] do
            images := List(b,x->One(soc));
            images[i] := y;
            f := GroupHomomorphismByImages(v,soc,b,images);
            shift := GroupHomomorphismByImages(g,g,gens,
                List(gens,x->x*Image(f,Image(q,x))));
            if shift=fail or not IsBijective(shift) then
                ScreenFail(Concatenation("A shift ",String(id)));
            fi;
            Add(perms,Permutation(shift,pts,OnPoints));
        od;
    od;
    return perms;
end;;

LpgCheck := function(id,orders)
    local g,p,z,soc,phi,h,r,d,s,ea,a,maxima,aut,syl,ap,autp,pts,
          shifts,m,t,ts,inner,w,bound,inside,strict,delta,next,context;
    g := SmallGroup(id[1],id[2]);
    p := SmallestPrimeDivisor(Size(g));
    z := Center(g);
    soc := Subgroup(g,Filtered(AsList(z),x->x^p=One(g)));
    phi := FrattiniSubgroup(g);
    h := ClosureGroup(phi,soc);
    r := LogInt(Size(soc),p);
    d := LogInt(Index(g,phi),p);
    s := LogInt(Index(h,phi),p);
    ea := Filtered(AllSubgroups(g),IsElementaryAbelian);
    a := LogInt(Maximum(List(ea,Size)),p);
    maxima := Filtered(ea,m->Size(m)=p^a);
    aut := AutSucc(g);
    syl := SylowSubgroup(aut,p);
    ap := LpgRank(syl,p);
    autp := Size(syl)=Size(aut);
    context := Concatenation(" [id,p,a,aAut,r,d,s]=",String([id,p,a,ap,r,d,s]));
    if autp and ((p<>2 and s<>0) or (p=2 and s>1)) then
        ScreenFail(Concatenation("B",context));
    fi;
    pts := AsList(g);
    shifts := LpgShifts(g,soc,h,pts,id);
    if ap<(d-s)*r or Size(Group(shifts,()))<>p^((d-s)*r) then
        ScreenFail(Concatenation("A shift rank",context));
    fi;
    ts := [];
    for m in maxima do
        t := LogInt(Index(m,Intersection(m,phi)),p);
        Add(ts,t);
        bound := a+(t-s-1)*r;
        if ap<bound+1 then
            ScreenFail(Concatenation("A first rank bound",context," t=",String(t)));
        fi;
        inner := List(MinimalGeneratingSet(m),
            x->Permutation(InnerAutomorphism(g,x),pts,OnPoints));
        w := Group(Concatenation(inner,shifts),());
        if not IsSubgroup(m,soc) or Size(Group(inner,()))<>p^(a-r)
           or not IsElementaryAbelian(w) or Size(w)<p^Maximum(bound,(d-s)*r)
           or Size(w)>p^ap then
            ScreenFail(Concatenation("A witness",context," t=",String(t)));
        fi;
    od;
    inside := ForAll(maxima,m->IsSubgroup(h,m));
    if ap<a then
        if not inside or Maximum(ts)>s or a<(d-s)*r+1 then
            ScreenFail(Concatenation("C rank drop",context));
        fi;
        if autp and NilpotencyClassOfGroup(g)<=2 and not IsCyclic(z) then
            ScreenFail(Concatenation("C centre",context));
        fi;
    fi;
    delta := inside and a>(d-s)*r and
             (NilpotencyClassOfGroup(g)>=3 or IsCyclic(z));
    strict := Maximum(ts)>=s+2 or (d-s)*r>a;
    next := fail;
    # Check the edge conclusions even on p-group edges outside cycles.
    if autp and Size(aut)>1 then
        if (not delta and ap<a) or (strict and ap<a+1) then
            ScreenFail(Concatenation("D edge",context));
        fi;
        if Size(aut) in orders then next := IdGroup(aut); fi;
    fi;
    return rec(id:=id,next:=next,a:=a,ap:=ap,delta:=delta,strict:=strict,
               mts:=Maximum(ts),s:=s,b:=(d-s)*r,count:=Length(maxima),
               varied:=Length(Set(ts))>1,oddAutP:=p<>2 and autp);
end;;

LpgRun := function()
    local ids,n,orders,rows,i,j,path,cycle,cyclic,x;
    ids := [[8,3]];
    for n in [2,3,4,5,7,8,9,16,25,27,49,125,343] do
        Append(ids,List(Difference([1..NumberSmallGroups(n)],
            List(Filtered(ids,k->k[1]=n),k->k[2])),k->[n,k]));
    od;
    # Include mixed t values, both strictness tests, nonabelian Delta cases,
    # and an odd-order group with a nontrivial p-group automorphism group.
    Append(ids,List(Concatenation([1..20],[25..30],[33,36,37,38,40,42,43,44,49,50]),i->[32,i]));
    Append(ids,List([18,19,25,31,33,35],i->[64,i]));
    Append(ids,List([1..10],i->[81,i]));
    Add(ids,[729,90]);
    orders := Set(ids,x->x[1]);
    rows := List(ids,id->LpgCheck(id,orders));
    cyclic := [];
    for i in [1..Length(rows)] do
        path := [];
        j := i;
        while j<>fail and not j in path do
            Add(path,j);
            j := Position(ids,rows[j].next);
        od;
        if j<>fail then
            cycle := List(path{[Position(path,j)..Length(path)]},k->rows[k]);
            UniteSet(cyclic,List(cycle,k->k.id));
            if ForAll(cycle,k->not k.delta) and
               (Length(Set(cycle,k->k.a))<>1 or
                ForAny(cycle,k->k.strict or k.mts>k.s+1 or k.a<k.b)) then
                ScreenFail(Concatenation("D cycle ",String(List(cycle,k->k.id))));
            fi;
        fi;
    od;
    Print("Groups ",Length(rows),", maxima ",Sum(rows,k->k.count),
          ", mixed t ",Number(rows,k->k.varied),", drops ",Number(rows,k->k.ap<k.a),
          ", Delta ",Number(rows,k->k.delta),", strict ",Number(rows,k->k.strict),
          ", odd Aut p ",Number(rows,k->k.oddAutP),", cycle members ",cyclic,"\n");
    if not [8,3] in cyclic or not ForAny(rows,k->k.oddAutP)
       or not ForAny(rows,k->k.varied) or not ForAny(rows,k->k.ap<k.a)
       or not ForAny(rows,k->k.mts>=k.s+2) or not ForAny(rows,k->k.a<k.b) then
        ScreenFail("missing test coverage");
    fi;
end;;
LpgRun();
ScreenPass();
