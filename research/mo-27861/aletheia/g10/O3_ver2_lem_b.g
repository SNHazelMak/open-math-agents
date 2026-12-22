ORDERS := Filtered([151..230], n -> not n in [192]);; ORDERS := Filtered(ORDERS, n -> not n in [64,128] or 'b' = 'd');;
OUT := "O3_ver2_lem_b.out";;
Read("O3_ver2_lemlib.g");
