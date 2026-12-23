for P in [SmallGroup(8,3),SmallGroup(8,4),SmallGroup(16,14),SmallGroup(64,100),SmallGroup(128,1000)] do
 t:=Runtime();
 L:=SubgroupsSolvableGroup(P,rec(consider:=ElementaryAbelianConsider));
 Print(IdGroup(P)," n=",Length(L)," bad=",Length(Filtered(L,H->not IsElementaryAbelian(H))),
       " rank=",Maximum(List(L,H->LogInt(Size(H),PrimePGroup(P)))),
       " ms=",Runtime()-t,"\n");
od;
QUIT_GAP(0);
