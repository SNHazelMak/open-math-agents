SizeScreen([4000,24]); LoadPackage("anupq"); Print(ANUPQData.binary,"\n"); G:=Pq(FreeGroup(2):Prime:=2,ClassBound:=2,PqWorkspace:=1000000); Print(Size(G),"\n"); QUIT;
