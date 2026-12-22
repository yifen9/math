module

public import B0041

public section

namespace P0012

open B0041.Statements

theorem thm_main : AlmostCommutingPermutations := B0041.R0094

theorem thm_upper : ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
    ∃ t : Fin d → Equiv.Perm (Fin n), PairwiseCommuting t ∧
      changeCount s t ^ d ≤ C * n ^ (d - 1) * defectCount s :=
  thm_main.1

theorem thm_lower : ∀ d k : ℕ, 2 ≤ d → 2 ≤ k →
    ∃ s : Fin d → Equiv.Perm {x : Fin d → ZMod k // x ≠ 0},
      (∀ i x, (s i x).1 = skipShift i x.1) ∧
      defectCount s = 3 * d.choose 2 ∧
      ∀ t : Fin d → Equiv.Perm {x : Fin d → ZMod k // x ≠ 0}, PairwiseCommuting t →
        k ^ (d - 1) ≤ 8 * (d + 1) * changeCount s t :=
  thm_main.2

end P0012
