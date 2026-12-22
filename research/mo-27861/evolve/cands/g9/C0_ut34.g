CAND := CallFuncList(function()
  local F, w, u, N, x, auto, a, b, d;
  F := GF(4);
  w := Z(4);
  u := function(r,s,t) return [[1,r,t],[0,1,s],[0,0,1]] * One(F); end;
  N := Group([u(1,0,0),u(w,0,0),u(0,1,0),u(0,w,0)]);
  x := GeneratorsOfGroup(N);
  auto := f -> GroupHomomorphismByImages(N,N,x,
    List(x,m -> f(m[1][2],m[2][3],m[1][3])));
  a := auto({r,s,t} -> u(r*w,s*w^2,t));
  b := auto({r,s,t} -> u(s,r,t+r*s));
  d := auto({r,s,t} -> u(r^2,s^2,t^2));
  return Image(IsomorphismPcGroup(SemidirectProduct(Group(a,b,d),N)));
end, []);
