Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_chain_22.g")]}, "chain.g"));
Marking8:=function() return Chain8(2,2); end;;
Candidate:=function() return Marking8()[1]; end;;
