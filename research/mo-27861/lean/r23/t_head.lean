
/- Even-abelianization (twisted) case, Route B: split the nilpotent factor into
its 2-part and odd part, measure the 2-part by the largest elementary abelian
2-subgroup, and pull an odd Sylow cycle out of the odd part. -/
namespace Twist
open Subgroup Direct Direct.PrimeReduction
attribute [local instance] Direct.levelGroup Direct.centerComm Direct.finiteNext

variable {K X Y P T : Type} [Group K] [Group X] [Group Y] [Group P] [Group T]

def IsEl (H : Subgroup X) : Prop := ∀ x ∈ H, x * x = 1

noncomputable def eaSize (X : Type) [Group X] : ℕ :=
  sSup {n | ∃ H : Subgroup X, IsEl H ∧ Nat.card H = n}

