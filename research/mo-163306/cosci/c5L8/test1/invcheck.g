SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("cosci/c5L8/test1/inversion.g");; for size in [16,32,64,128,256,512] do InversionTest(size,Union([1..Minimum(25,NumberSmallGroups(size))],[NumberSmallGroups(size)-6..NumberSmallGroups(size)]));od;
QUIT;
