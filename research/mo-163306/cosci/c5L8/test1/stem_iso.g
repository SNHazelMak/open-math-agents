SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("cosci/c1/test1/cand_stem.g");;p:=Candidate();;a:=Pcgs(p);; m:=Subgroup(p,a{[1,2,4,5,6,7,8,10,11,12]});;n:=Subgroup(p,a{[3..12]});;d:=Intersection(m,n);;iso:=GroupHomomorphismByImages(m,n,a{[1,2,4,5,6,7,8,10,11,12]},a{[3,4,6,5,9,8,7,11,10,12]});; Assert(0,IsBijective(iso));;for v in [[1,0],[0,1],[1,1]] do r:=a[3]*a[1]^v[1]*a[2]^v[2]; c:=ClosureGroup(d,r); z:=a[5]*a[8]^v[1]; j:=GroupHomomorphismByImages(n,c,a{[3..12]},[r,a[4],z,a[6]*z^v[2],a[7]*z^v[1],Comm(a[4],r),r^2,a[10],a[11],a[12]]);Print("direction ",v," t4 ",r^4," iso ",j<>fail and IsBijective(j),"\n");od;
QUIT;
