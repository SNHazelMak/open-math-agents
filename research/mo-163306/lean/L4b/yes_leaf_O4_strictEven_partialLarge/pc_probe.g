# Consistent? pc presentation with the forced symmetric square and centre orbit.
SizeScreen([2000, 16]);;

TryPC := function(tag, twist)
  local g, c, P, one, con, pow;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  one := One(g[1]);
  con := function(i, j, h)
    if h <> g[i] then SetConjugate(c, i, j, h); fi;
  end;
  pow := function(i, h)
    if not IsOne(h) then SetPower(c, i, h); fi;
  end;
  # powers: x^2=p=g5, y^2=q=g6, t^2=v=g4, v^2=g11, a^2=1, b^2=1
  pow(1, g[5]);
  pow(2, g[6]);
  pow(3, g[4]);
  pow(4, g[11]);
  # [y,x]=1 already. t^x = t*a, t^y = t*b
  con(3, 1, g[3] * g[7]);
  con(3, 2, g[3] * g[8]);
  # v^x = v*u, v^y = v*w   (u=g9, w=g10) as computed from [t^2,x]=[t,x]^t[t,x]
  con(4, 1, g[4] * g[9]);
  con(4, 2, g[4] * g[10]);
  # a^t = a*u, b^t = b*w
  con(7, 3, g[7] * g[9]);
  con(8, 3, g[8] * g[10]);
  # optional twists: how x,y move a,b
  if twist[1] = 1 then con(7, 1, g[7] * g[12]); fi;
  if twist[2] = 1 then con(8, 2, g[8] * g[12]); fi;
  if twist[3] = 1 then con(7, 2, g[7] * g[13]); fi;
  if twist[4] = 1 then con(8, 1, g[8] * g[13]); fi;
  # p^t = p (a^2=1), but p^y maybe
  if twist[5] = 1 then con(5, 3, g[5] * g[11]); fi;
  P := GroupByRws(c);
  Print(tag, " consistent ", IsInternallyConsistent(Pcgs(P)),
        " |P|=", Size(P), " cl=", NilpotencyClassOfGroup(P),
        " exp=", Exponent(P), " ab=", AbelianInvariants(P), "\n");
  return P;
end;

Print("PC start\n");
TryPC("base", [0, 0, 0, 0, 0]);
TryPC("xx", [1, 1, 0, 0, 0]);
TryPC("cross", [0, 0, 1, 1, 0]);
TryPC("both", [1, 1, 1, 1, 0]);
TryPC("pt", [0, 0, 0, 0, 1]);
Print("PC done\n");
QUIT;
