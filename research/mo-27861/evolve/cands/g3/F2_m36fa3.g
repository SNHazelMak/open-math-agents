# Twisted: AGammaL(1,8) x M(3^6), M(3^6) = C243:C3 = SmallGroup(729,94)
FTMeta := function(m, r) local x, y; x := PermList(Concatenation([2..m],[1])); y := PermList(List([0..m-1], i -> (r*i mod m) + 1)); return Group(x, y); end;
FA := [3];
CAND := FTMeta(243, 82);
