cov := function(XX) local e, G; e := EpimorphismSchurCover(XX); G := Image(IsomorphismPermGroup(Source(e))); return Image(SmallerDegreePermutationRepresentation(G)); end;
CAND := cov(PGL(2,9));

