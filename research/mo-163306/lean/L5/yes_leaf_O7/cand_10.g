# Case-I class-four repair, transported through the cand_8 kernel isomorphism.
Candidate:=function()
 local a,F,r,i,j,tail,rel,e,listed;
 F:=FreeGroup(15); a:=GeneratorsOfGroup(F); r:=[]; listed:=[];
 Add(r,a[1]^(-2)*a[6]); Add(r,a[3]^(-2)*a[9]); Add(r,a[5]^(-2)*a[12]);
 for i in [2,4,6,7,8,9] do Add(r,a[i]^(-2)*a[13]); od;
 for i in [10,11,12,13,15] do Add(r,a[i]^2); od;
 Add(r,a[14]^(-2)*a[15]);
 for tail in [[2,1,7],[3,1,6],[3,2,7],[4,3,8],[5,1,11],
              [5,2,14],[5,4,14],[5,3,10,11],[6,2,10,13],[7,1,10],
              [8,3,11],[9,4,11,13],[4,1,13],[6,3,13],[7,6,13],
              [9,8,13],[10,1,13],[10,3,13],[11,3,13],[7,2,13],
              [7,3,13],[8,4,13]] do
  rel:=a[tail[1]]^a[tail[2]];
  Add(r,rel*(a[tail[1]]*Product(a{tail{[3..Length(tail)]}}))^-1);
  Add(listed,[tail[1],tail[2]]);
 od;
 for i in [2..15] do for j in [1..i-1] do
  if not [i,j] in listed then Add(r,Comm(a[i],a[j])); fi;
 od; od;
 e:=EpimorphismPGroup(F/r,2,5);
 return Image(e);
end;;
