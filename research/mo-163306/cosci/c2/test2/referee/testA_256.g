Read("cosci/c2/test2/referee/testA_lib.g");;
TestA(256,List([0..2000],j->1+((j*26759) mod 56092)),480000);
QUIT;
