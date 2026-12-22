namespace OMA.R_oeis_a366724_R1

def H3 : Prop :=
  ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
    t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
    ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
      (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
        t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
      t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1)

end OMA.R_oeis_a366724_R1
