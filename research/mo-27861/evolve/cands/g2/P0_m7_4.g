# M(7^4) = C343:C7
P0Meta := function(m, r) local x, y; x := PermList(Concatenation([2..m],[1])); y := PermList(List([0..m-1], i -> (r*i mod m) + 1)); return Group(x, y); end;
CAND := P0Meta(343, 50);
