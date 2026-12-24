SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("cosci/c5L8/test1/inversion.g");;for n in [16,32,64,128,256,512] do a:=DirectProduct(DihedralGroup(IsPcGroup,n/4),CyclicGroup(IsPcGroup,4)); b:=DirectProduct(CyclicGroup(IsPcGroup,n/2),CyclicGroup(IsPcGroup,2)); InversionTest(n,[a,b]);od;
QUIT;
