module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.Linarith

public section

namespace P0003

theorem bezout_mulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (b : ι → ℤ) (x y : κ → ℤ)
    (m m' : ℤ) (hx : A.mulVec x = m • b) (hy : A.mulVec y = m' • b) (h : Int.gcd m m' = 1) :
    (∃ g g' : ℤ, g * m + g' * m' = 1) ∧
      ∀ g g' : ℤ, g * m + g' * m' = 1 → A.mulVec (g • x + g' • y) = b := by
  refine ⟨⟨Int.gcdA m m', Int.gcdB m m', ?_⟩, fun g g' hg => ?_⟩
  · have e := Int.gcd_eq_gcd_ab m m'
    rw [h, Nat.cast_one] at e
    linarith
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy, smul_smul, smul_smul,
      ← add_smul, hg, one_smul]

end P0003
