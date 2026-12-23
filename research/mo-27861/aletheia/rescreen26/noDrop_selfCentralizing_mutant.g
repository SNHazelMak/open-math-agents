Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

CentralPPart := function(X,p)
  return Subgroup(X,Filtered(AsList(Center(X)),x -> x^p=One(X)));
end;;

# Every maximal elementary subgroup contains S(C). If it is larger,
# conjugate a noncentral member to a class representative x and descend
# into C_C(x). Normal maxima of X are unchanged by all such conjugations.
MaxData := function(X,p)
  local seen,best,normals,visit;
  seen := []; best := 0; normals := [];
  visit := function(C)
    local class,x,leaf,E;
    if C in seen then return; fi;
    Add(seen,C);
    leaf := true;
    for class in ConjugacyClasses(C) do
      if Size(class)=1 then continue; fi;
      x := Representative(class);
      if x^p=One(X) then
        leaf := false;
        visit(Centralizer(C,x));
      fi;
    od;
    if leaf then
      E := CentralPPart(C,p);
      if Size(E)>best then best := Size(E); normals := []; fi;
      if Size(E)=best and IsNormal(X,E) then AddSet(normals,E); fi;
    fi;
  end;
  visit(X);
  return rec(rank:=LogInt(best,p),normals:=normals);
end;;

CheckPrime := function(p,limit)
  local k,n,i,P,Z,H,bound,D,M,A,r,B,full,weak,near,total,firstFailure,
        edgeP,edgeA,frattiniA,grows,detail;
  total := 0; weak := 0; full := 0; near := 0; firstFailure := fail;
  for k in [1..limit] do
    n := p^k;
    for i in [1..NumberSmallGroups(n)] do
      total := total+1;
      P := SmallGroup(n,i);
      if IsAbelian(P) then continue; fi;
      Z := Center(P);
      if Size(Z)<=p or not IsElementaryAbelian(Z) then continue; fi;
      H := FrattiniSubgroup(P);
      if not IsSubgroup(H,Z) then continue; fi; # S(P)=Z

      # f in Hom(P/H,Z) gives x -> x f(xH); as Z <= H these compose
      # by addition and embed an elementary subgroup of A. A maximum
      # in nonabelian P must be proper and all its elements satisfy x^p=1.
      bound := Size(Z)^LogInt(Index(P,H),p);
      if bound>=n or Number(AsList(P),x -> x^p=One(P))<bound then continue; fi;
      D := MaxData(P,p);
      if p^D.rank<bound or Length(D.normals)<>1 then continue; fi;
      M := D.normals[1];
      if Centralizer(P,M)<>M then continue; fi;
      A := AutSucc(P);
      if not IsPGroup(A) then continue; fi;
      r := MaxData(A,p).rank;
      edgeP := r=D.rank;
      frattiniA := IsSubgroup(FrattiniSubgroup(A),CentralPPart(A,p));
      edgeA := false;
      if edgeP then
        weak := weak+1;
        if frattiniA and not IsAbelian(A) then
          B := AutSucc(A);
          edgeA := IsPGroup(B) and MaxData(B,p).rank=r;
          if edgeA then full := full+1; fi;
        fi;
      fi;
      grows := n<Size(A);
      detail := Concatenation("P=",String([n,i])," ranks=",String([D.rank,r]),
                              " |A|=",String(Size(A)));
      Print(detail," weak=",edgeP," full=",edgeP and frattiniA and edgeA,"\n");
      if edgeP and not (frattiniA and edgeA) and not grows then
        ScreenFail(Concatenation("weak ",detail));
      fi;

      # Keep strict-growth checks nonvacuous on the surviving structural
      # controls even when rank equality eliminates the whole sample.
      if not edgeP then
        near := near+1;
        if not grows then ScreenFail(Concatenation("control ",detail)); fi;
      fi;
      # With all structural and Frattini assumptions fixed, test
      # Mutant: Edge(P) and Edge(A) <=> strict growth.
      if frattiniA and not IsAbelian(A) and firstFailure=fail then
        if (edgeP and edgeA)<>grows then firstFailure := detail; fi;
      fi;
    od;
  od;
  Print("p=",p," tested=",total," full=",full," weakened=",weak,
        " rank-mismatch controls=",near,"\n");
  return rec(near:=near,failure:=firstFailure);
end;;

RunScreen := function()
  local D,results,t;
  D := MaxData(SmallGroup(8,3),2);
  if D.rank<>2 or Length(D.normals)<>2 then ScreenFail("D8 maxima"); fi;
  results := [CheckPrime(2,7),CheckPrime(3,6)];
  if Sum(results,t -> t.near)=0 then ScreenFail("no structural controls"); fi;
  for t in results do
    if t.failure<>fail then ScreenFail(t.failure); fi;
  od;
end;;
RunScreen();
ScreenPass();
