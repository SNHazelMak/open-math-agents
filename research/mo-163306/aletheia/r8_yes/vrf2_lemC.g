ORDERS:=[64];; TLIM:=540;; CAP:=10^6;; FILT:=D->(RankPGroup(D)=5 and DerivedSubgroup(D)=FrattiniSubgroup(D) and not IsAbelian(D)) or (RankPGroup(D)<=3 and not IsCyclic(D));; Read("vrf2_lemmas.g");
