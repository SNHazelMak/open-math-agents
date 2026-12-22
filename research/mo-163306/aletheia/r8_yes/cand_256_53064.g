Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_256_53064.g")]}, "build.g"));
Marking8:=function()
  return Build8(256,53064,[[250,21,25,29,6],[116,20,27,88,6],[2,138,76,27,6],36]);
end;;
Candidate:=function() return Marking8()[1]; end;;
