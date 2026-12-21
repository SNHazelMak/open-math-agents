# M(13^4) = C2197:C13
P0Meta := function(m, r) local x, y; x := PermList(Concatenation([2..m],[1])); y := PermList(List([0..m-1], i -> (r*i mod m) + 1)); return Group(x, y); end;
CAND := P0Meta(2197, 170);
