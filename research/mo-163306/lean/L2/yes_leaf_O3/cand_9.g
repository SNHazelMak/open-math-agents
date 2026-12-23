# Direct product of the O3-shaped 8192 group with C2.
Candidate:=function()
 local P;
 P:=PcGroupCode(37578975383070243823587139667455833941116109996308645299719960917184426210511126713083977146035824350847021063,8192);
 return DirectProduct(P,CyclicGroup(IsPcGroup,2));
end;;
