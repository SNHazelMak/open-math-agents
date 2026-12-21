# M(5^4) = C125:C5 twisted by A = C2 (H = S_n)
F1Meta := function(m, r) local x, y; x := PermList(Concatenation([2..m],[1])); y := PermList(List([0..m-1], i -> (r*i mod m) + 1)); return Group(x, y); end;
FA := [2];
CAND := F1Meta(125, 26);
