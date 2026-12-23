Read("cosci/c4/test1/lib.g");;
X4:=Image(IsomorphismPcGroup(SylowSubgroup(GL(3,4),2)));;
D4:=First(AllSubgroups(X4),A->Size(A)=16 and IsElementaryAbelian(A));;
N4:=D4;;
for i4 in [1,2,4,8] do
 if i4=1 then P4:=X4;N4:=D4;
 else
  P4:=DirectProduct(X4,CyclicGroup(IsPcGroup,i4));
  N4:=ClosureGroup(Image(Embedding(P4,1),D4),Image(Embedding(P4,2)));
 fi;
 p4:=Polar4(P4);s4:=Stats4();
 G4:=Filtered(MaximalSubgroups(P4),g->IsSubset(g,N4));
 Assert(0,Plane4(p4,N4,G4,s4));
 Assert(0,Length4(CD4(p4,P4).mem,Mask4(p4,N4),Mask4(p4,P4))=1);
 Assert(0,ForAll(RightTransversal(P4,N4),g->g in N4 or Index(N4,Centralizer(N4,g))=4));
 Assert(0,IsElementaryAbelian(P4/N4));
 Print("local ",Size(P4)," ",s4,"\n");
od;
