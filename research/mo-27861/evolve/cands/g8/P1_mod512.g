LoadPackage("autpgrp");;
P1mod := function()
  local x, y;
  x := PermList(Concatenation([2..256], [1]));
  y := PermList(List([0..255], i -> 1 + ((129*i) mod 256)));
  return Image(IsomorphismPcGroup(Group(x,y)));
end;
CAND := P1mod();
