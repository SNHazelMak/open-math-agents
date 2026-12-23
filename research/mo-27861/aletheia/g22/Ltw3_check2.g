Read("../screenlib.g");
ScreenSelfTest();

# Independent test: realize the C2 twist via Aut(S3 x N) and strip S3.
# Only retain cases with nilpotent F_C2(N), so its order determines when
# the upper central series has reached it.
SizeEA := function(G)
  local s, c, H, S, verts, best, expand;
  if Size(G)>64 then
    # Maximum pairwise commuting set of involution cosets modulo Z(G)[2].
    S:=Subgroup(G,Filtered(Centre(G),x->x^2=One(G)));
    verts:=Filtered(AsList(RightTransversal(G,S)),x->not x in S and x^2=One(G));
    best:=0;
    expand:=function(l,k)
      local x;
      if k>best then best:=k; fi;
      while k+Length(l)>best do
        x:=l[Length(l)];
        l:=l{[1..Length(l)-1]};
        expand(Filtered(l,y->x*y=y*x),k+1);
      od;
    end;
    expand(verts,0);
    return (1+best)*Size(S);
  fi;
  s:=1;
  for c in ConjugacyClassesSubgroups(G) do
    H:=Representative(c);
    if IsAbelian(H) and Exponent(H)<=2 then s:=Maximum(s,Size(H)); fi;
  od;
  return s;
end;;
FullStep := function(N)
  local K, G, B, T, H, s;
  K:=SmallGroup(6,1);
  G:=DirectProduct(K,N);
  B:=AutSucc(G);
  s:=Number(Centre(N),x->x^2=One(N))*Size(AutomorphismGroup(N));
  if Size(B)<>6*s then ScreenFail("complete base order"); fi;
  T:=UpperCentralSeries(B);
  H:=First(T,x->Size(x)=s);
  if H=fail or not IsNilpotentGroup(H) then ScreenFail("missing nilpotent factor"); fi;
  return Image(IsomorphismPcGroup(H));
end;;
for pp in [[1,1],[2,1],[4,1],[8,3],[16,3]] do
  P:=SmallGroup(pp[1],pp[2]);;
  for q in [1,3,5] do
    N:=DirectProduct(P,CyclicGroup(q));;
    Y:=FullStep(N);;
    a:=SizeEA(N);; b:=SizeEA(Y);;
    Print("P=",pp," T=C",q," |Y|=",Size(Y)," ranks=",LogInt(a,2),",",LogInt(b,2),"\n");
    if b<a or (q>1 and b=a) then ScreenFail("odd part"); fi;
    if q=1 and pp=[8,3] then
      V:=FullStep(Y);; v:=SizeEA(V);;
      Print("D8 second successor |V|=",Size(V)," rank=",LogInt(v,2),"\n");
      if v<=b then ScreenFail("second edge"); fi;
    fi;
  od;
od;
ScreenPass();
