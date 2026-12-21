# Twisted: S_n-type complete H (ab C2) x (C2 x M(5^4)): the Aut-fixed C2 of the centre is re-added by Hom(C2, Z) at each step
FTMeta := function(m, r) local x, y; x := PermList(Concatenation([2..m],[1])); y := PermList(List([0..m-1], i -> (r*i mod m) + 1)); return Group(x, y); end;
FA := [2];
CAND := DirectProduct(Group((1,2)), FTMeta(125, 26));

