# Central product with C4, identifying a central involution.
Candidate:=function()
 local P,C,X,e1,e2,z,c,L;
 P:=PcGroupCode(37578975383070243823587139667455833941116109996308645299719960917184426210511126713083977146035824350847021063,8192);
 C:=CyclicGroup(IsPcGroup,4); c:=MinimalGeneratingSet(C)[1];
 X:=DirectProduct(P,C); e1:=Embedding(X,1); e2:=Embedding(X,2);
 z:=First(Elements(Omega(Centre(P),2,1)),x->x<>One(P));
 L:=Subgroup(X,[Image(e1,z)*Image(e2,c^2)]);
 return Image(IsomorphismPcGroup(X/L));
end;;
