Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_128_1621.g")]}, "build.g"));
Marking8:=function()
  return Build8(128,1621,[[65,52,21,24],[114,17,59,26],[2,47,97,23],6]);
end;;
Candidate:=function() return Marking8()[1]; end;;
