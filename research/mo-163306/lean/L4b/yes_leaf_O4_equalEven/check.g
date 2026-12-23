# Run from research/mo-163306. These are diagnostics of the intended marking,
# not a second search over kernels.
SizeScreen([4000,24]);;
Read("lean/L4b/yes_leaf_O4_equalEven/extension.g");;
Read("evolve/evaluate.g");;
EEVerify:=function(k,sq,r)
 local b,P,m,n,g,X,d,H,J,B,C,I,G,inv,all;
 b:=EETwist(EEAction(0,2,0,0,[2,3]),sq,r);
 P:=b[1];m:=b[2];n:=b[3];g:=b[4];d:=Intersection(m,n);
 X:=Subgroup(P,g{[6..13]});
 H:=ClosureGroup(X,Group(g[3],g[4]));
 J:=ClosureGroup(X,Group(g[1]^2,g[5]));
 B:=Centre(H); C:=Centre(J); I:=Intersection(B,C);
 Assert(0,IsNormal(P,m) and IsNormal(P,n) and Size(d)=1024);
 Assert(0,AbelianInvariants(P/m)=[4] and AbelianInvariants(P/n)=[2,2]);
 Assert(0,Size(B)=64 and Size(C)=64 and Size(I)=16);
 if k=6 then
  Assert(0,Order(g[1]^2)=4 and Order(g[6])=2 and Order(g[1]^2*g[6])=2);
 fi;
 G:=List([g[3],g[4],g[3]*g[4]],x->ClosureGroup(n,x));
 all:=Concatenation([m,n],G);
 inv:=List(all,EvInv);
 Print("candidate ",k," |X|=",Size(X)," Pab=",AbelianInvariants(P),
       " derived increments=",List(G,Y->Index(DerivedSubgroup(Y),DerivedSubgroup(n))),
       " Z(D)=",AbelianInvariants(Centre(d))," Z(P)=",AbelianInvariants(Centre(P)),
       " C_P(N)=Z(N): ",Centralizer(P,n)=Centre(n),"\n");
 Print(" MN ",Filtered([1..14],i->inv[1][i]<>inv[2][i]),
       " lines ",Filtered([1..14],i->Size(Set([3..5],j->inv[j][i]))>1),
       " class ",List(all,NilpotencyClassOfGroup),
       " Omega ",List(inv,x->x[11]),
       " inv+1 ",List(all,Y->Number(AsList(Y),x->IsOne(x^2))),"\n");
 Print(" fixed index on C for vx,vy,vxy ",
       List([g[3],g[4],g[3]*g[4]],x->Index(C,Centralizer(C,g[2]*x))),
       " weight log2 for J and <J,vx>: ",LogInt(Size(J)*Size(C),2)," ",
       LogInt(Size(ClosureGroup(J,g[2]*g[3]))*Size(Centralizer(C,g[2]*g[3])),2),"\n");
end;;
EEVerify(4,[2,2,0],[0,64,12,8,4,176,112,20,16,36,0,176,68,4,4]);
EEVerify(5,[3,2,0],[0,68,8,0,0,160,112,16,80,44,0,160,68,0,4]);
EEVerify(6,[3,2,0],[2,71,9,2,2,163,115,19,82,44,0,224,68,1,4]);
QUIT;
