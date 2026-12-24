SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("cosci/c5L8/test1/affine.g");;for n in [16,32,64] do AffineRun(n,[1..NumberSmallGroups(n)]);od;for n in [128,256,512] do AffineRun(n,[1..75]);od;
QUIT;
