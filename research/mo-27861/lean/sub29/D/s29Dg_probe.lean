import Mathlib
open Subgroup
variable {P : Type} [Group P]
#synth CommGroup (center P)
#check Subgroup.card_le_card_of_le
#check Subgroup.card_le_of_le
#check Subgroup.card_le_card_group
#check Subgroup.map_zpowers_eq
#check MonoidHom.map_zpowers
#check mul_inv_eq_one
#check div_eq_one
#check mul_right_cancel_iff
#check mul_left_cancel_iff
#check MonoidHom.one_apply
#check Subgroup.mul_def
#check Subgroup.coe_mul
#check Subgroup.coe_inv
#check Subgroup.mem_map
#check Subgroup.map_mono
#check MonoidHom.toOneHom
#check MonoidHom.mul_apply
#check MulEquiv.ofBijective
#check Nat.card_pos
