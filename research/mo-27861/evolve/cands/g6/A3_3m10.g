cov := function(XX) local e, G; e := EpimorphismSchurCover(XX); G := Image(IsomorphismPermGroup(Source(e))); return Image(SmallerDegreePermutationRepresentation(G)); end;
m10 := function() local A, s; A := AutomorphismGroup(AlternatingGroup(6)); A := Image(IsomorphismPermGroup(A)); return First(Filtered(NormalSubgroups(A), M -> Index(A,M)=2), M -> AbelianInvariantsMultiplier(M)=[3]); end;
CAND := cov(m10());

