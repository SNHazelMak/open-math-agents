SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("cosci/c5L8/test1/transfer.g");; for size in [16,32,64,128] do TransferTest(size,[1..NumberSmallGroups(size)]);od;TransferTest(256,List([0..550],i->102+101*i));TransferTest(512,[10,10010..1000010]);
QUIT;
