SizeScreen([4000,24]);;
Read("../../evolve/evaluate.g");;
for file in ["cand_Q8_product.g","cand_Q8_central.g","cand_F1.g","cand_F1_near.g","cand_F2.g","cand_F3.g",
             "cand_F5.g","cand_F7.g","cand_central.g"] do
  Print(file,"\n");
  Read(file);
  EvMain();
od;
QUIT;
