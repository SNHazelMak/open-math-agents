SizeScreen([4000,24]);;
# Probe the Part D inference "every A_v is abelian / [X,H]=1".
# Start from the reviewer's control-10 relations and force h^c = h^{-1}.
Check:=function(ok,label) if not ok then Print("FAIL ",label,"\n"); return false; fi; return true; end;;
Build:=function(invert)
  local L,a,t,x,y,d,k,h,f,e,b,c,rels,comm,j,l,Q,ep,P,D,M,N,H,F,X,R,gens;
  L:=FreeGroup(10); a:=GeneratorsOfGroup(L);
  t:=a[1]; x:=a[2]; y:=a[3]; d:=a[4]; k:=a[5]; h:=a[6]; f:=a[7]; e:=a[8]; b:=a[9]; c:=a[10];
  rels:=[t^4,x^4,y^4,d^4,k^2,h^4,f^4,e^2,b^2,c^4];
  comm:=List([1..10],j->List([1..10],l->One(L)));
  comm[4][1]:=f; comm[5][1]:=b;
  Add(rels,b/h^2);
  comm[4][2]:=h; comm[4][3]:=e;
  comm[6][2]:=h^2; comm[7][1]:=f^2;
  Append(rels,[x^2,y^2]);
  Add(rels,c^2/h^2);
  comm[3][1]:=c; comm[10][3]:=h^2;
  comm[10][4]:=h^2; comm[8][1]:=h^2;
  comm[3][2]:=h; comm[6][3]:=h^2; comm[6][4]:=h^2;
  if invert then comm[6][10]:=h^2; fi;
  for j in [2..10] do for l in [1..j-1] do Add(rels,Comm(a[j],a[l])/comm[j][l]); od; od;
  Q:=L/rels; ep:=EpimorphismPGroup(Q,2,6); P:=Image(ep);
  a:=List(GeneratorsOfGroup(Q),z->Image(ep,z));
  t:=a[1]; x:=a[2]; y:=a[3]; d:=a[4]; h:=a[6]; f:=a[7]; e:=a[8]; c:=a[10];
  D:=Subgroup(P,Concatenation(a{[4..10]},[x^2,y^2,t^4]));
  M:=ClosureGroup(D,[x,y]); N:=ClosureGroup(D,t);
  H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); X:=DerivedSubgroup(P); R:=ClosureGroup(H,F);
  gens:=[Size(P),Index(P,D),Index(P,M),Index(P,N),IsNormal(P,M),IsNormal(P,N),
          Intersection(M,N)=D, not t^2 in D,
          AbelianInvariants(H), AbelianInvariants(F),
          Size(CommutatorSubgroup(X,H)), Size(CommutatorSubgroup(X,R)),
          Order(Comm(h,c)), h^c=h^(-1)];
  return gens;
end;;
Print("no forced inversion: ",Build(false),"\n");
Print("forced h^c=h^{-1}: ",Build(true),"\n");
Print("done\n");
QUIT;
