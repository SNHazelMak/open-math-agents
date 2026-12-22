SizeScreen([4000,24]);;
x := (1,2,3,4,5);;
a := (2,3,5,4);;
CheckScope := function(b, c)
  local P,M,N,D,K,f;
  if c=() then
    P:=Group(x,a,b); M:=Group(x,b); N:=Group(x,a^2);
  else
    P:=Group(x,a,b,c); M:=Group(x,b,c); N:=Group(x,a);
  fi;
  D:=Intersection(M,N);
  K:=First(MaximalSubgroups(P),H->IsSubgroup(H,M) and Index(P,H)=2);
  f:=FrattiniSubgroup(P);
  Print("SCOPE ",
    rec(order:=Size(P), id:=IdGroup(P), M:=IdGroup(M), N:=IdGroup(N),
        normal:=ForAll([M,N],H->IsNormal(P,H)), PM:=IdGroup(P/M),
        PN:=IdGroup(P/N), D:=Size(D), MN:=Size(ClosureGroup(M,N)),
        K:=Size(K), Phi:=Size(f), dP:=Length(MinimalGeneratingSet(P)),
        PhiD:=Size(ClosureGroup(f,D)), KN:=Size(Intersection(K,N)),
        NcontainedMPhi:=IsSubgroup(ClosureGroup(M,f),N)),
    "\n");
end;;
CheckScope(a^2*(6,7),());
CheckScope((6,7),(8,9));
QUIT;
