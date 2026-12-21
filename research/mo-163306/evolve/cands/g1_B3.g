# g1_B3: no improvement found. Symmetric (sigma-closed) variants tested: [a^4,[a,b]^4] gave |P|=2^20 (over limit); [a^4,[a,b]^2,[[a,b],a]^2] and [a^4,[a,b]^2] gave scores 61.4/64.6. Falls back to seedB group (SmallGroup(128,48)).
Candidate := function()
  return SmallGroup(128, 48);
end;
