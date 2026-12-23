Read("s1lib.g");; st := RunQ(3, 330000, 16);; Print("NHITS ", Length(HITS), "\n");; if Length(HITS)>0 then h:=HITS[1];; PrintTo("hit_q3.txt", h.tag, "\n", CodePcGroup(h.Y), "\n", List(GeneratorsOfGroup(h.Da), x->ExponentsOfPcElement(Pcgs(h.Y),x)), "\n", List(GeneratorsOfGroup(h.Db), x->ExponentsOfPcElement(Pcgs(h.Y),x)), "\n"); fi;
QUIT;


