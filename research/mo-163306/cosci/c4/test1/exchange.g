Read("cosci/c4/test1/lib.g");;
Exchange4:=function(X,A,E)
 local H,K,B,C,Q,S,s,Z,R,V,U;
 H:=X;K:=Centre(X);C:=Centre(A);Q:=Centralizer(X,E);B:=Intersection(A,Q);
 Assert(0,IsNormal(H,A) and IsNormal(H,E) and IsElementaryAbelian(C) and IsElementaryAbelian(E));
 Assert(0,Index(H,A)=4 and Index(H,Q)=4 and Size(E)=Size(C) and Index(C,K)=4);
 Assert(0,ClosureGroup(A,E)=H and Intersection(E,C)=K and ClosureGroup(B,C)=A);
 Assert(0,IsSubset(K,CommutatorSubgroup(C,E)));
 R:=CommutatorSubgroup(C,E);
 Assert(0,ClosureGroup(DerivedSubgroup(A),R)=DerivedSubgroup(H));
 Assert(0,ClosureGroup(FrattiniSubgroup(A),R)=FrattiniSubgroup(H));
 Assert(0,CommutatorSubgroup(DerivedSubgroup(A),A)=CommutatorSubgroup(DerivedSubgroup(H),H));
 Assert(0,Agemo(FrattiniSubgroup(A),2,1)=Agemo(FrattiniSubgroup(H),2,1));
 Print("exchange |H,A,C,B,[C,E],gamma3,Frattini^2| ",
 [Size(H),Size(A),Size(C),Size(B),Size(R),Size(CommutatorSubgroup(DerivedSubgroup(A),A)),Size(Agemo(FrattiniSubgroup(H),2,1))],"\n");
end;;
ExRun4:=function()
 local X,Y,V,Z,A,E,P,Q,T,c;
 X:=Image(IsomorphismPcGroup(SylowSubgroup(GL(3,4),2)));
 Y:=Filtered(AllSubgroups(X),a->Size(a)=16 and IsElementaryAbelian(a));
 Exchange4(X,Y[1],Y[2]);
 for V in [CyclicGroup(IsPcGroup,2),ElementaryAbelianGroup(IsPcGroup,4),DihedralGroup(IsPcGroup,8),
   DihedralGroup(IsPcGroup,16),DihedralGroup(IsPcGroup,32),X] do
  P:=DirectProduct(X,V);Q:=Embedding(P,1);T:=Embedding(P,2);
  A:=ClosureGroup(Image(Q,Y[1]),Image(T));
  E:=ClosureGroup(Image(Q,Y[2]),Image(T,Centre(V)));
  Exchange4(P,A,E);
 od;
end;;
ExRun4();
