# Central product with C4, identifying the other independent central involution.
Candidate:=function()
 local P,C,X,e1,e2,zs,c,L;
 P:=PcGroupCode(37578975383070243823587139667455833941116109996308645299719960917184426210511126713083977146035824350847021063,8192);
 C:=CyclicGroup(IsPcGroup,4); c:=MinimalGeneratingSet(C)[1];
 X:=DirectProduct(P,C); e1:=Embedding(X,1); e2:=Embedding(X,2);
 zs:=Filtered(Elements(Omega(Centre(P),2,1)),x->x<>One(P));
 L:=Subgroup(X,[Image(e1,zs[3])*Image(e2,c^2)]);
 return Image(IsomorphismPcGroup(X/L));
end;;
