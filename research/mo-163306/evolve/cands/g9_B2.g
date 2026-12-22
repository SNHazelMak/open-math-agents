# Subgroup of (C8 x C4) wr C2, equivalently the full wreath product:
# base (C8 x C4)^2, top C2 swapping the two factors. |P|=2048, d=3, class 4.
# The swap is the transposition in the symmetric group of the wreath; the three
# lines of a C2^2 quotient are compared directly (no amalgam).
Candidate := function()
  local g9B2U, g9B2T, g9B2W;
  g9B2U := AbelianGroup([8, 4]);
  g9B2T := Group((1, 2));
  g9B2W := WreathProduct(g9B2U, g9B2T);
  return Image(IsomorphismPcGroup(g9B2W));
end;
