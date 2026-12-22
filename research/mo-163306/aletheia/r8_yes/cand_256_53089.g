Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_256_53089.g")]}, "build.g"));
Marking8:=function()
  return Build8(256,53089,[[11,3,26,5,33],[115,3,4,5,6],[2,3,4,151,154],1]);
end;;
Candidate:=function() return Marking8()[1]; end;;
