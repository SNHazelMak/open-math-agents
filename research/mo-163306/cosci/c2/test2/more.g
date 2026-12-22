SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
Test2(512,Concatenation([[128,560],[256,1736],[256,3755]],List([0..5175],j->1+2027*j)),67000);
moreIDs2:=Archive2(256);;
Test2(256,moreIDs2{[2042..Length(moreIDs2)]},140000);
