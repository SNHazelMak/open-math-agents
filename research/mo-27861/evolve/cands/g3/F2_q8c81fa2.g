# Twisted: S4-type complete H (ab C2) x (Q8:C81)
FTQ := Image(IsomorphismPermGroup(QuaternionGroup(8)));
FTa := First(AutomorphismGroup(FTQ), a -> Order(a) = 3);
FTQC := function(n) local C; C := CyclicGroup(n);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, GroupHomomorphismByImages(C, Group(FTa), [MinimalGeneratingSet(C)[1]], [FTa]), FTQ))); end;FA := [2];
CAND := FTQC(81);
