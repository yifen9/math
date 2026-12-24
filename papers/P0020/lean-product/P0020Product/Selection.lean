module

public import P0020Product.Theorems
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

namespace P0020Product

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem cor_selection_norm (n : Type) [Fintype n] [DecidableEq n] (m : ℕ)
    (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] (p : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → Matrix n n ℂ)
    (ε : ℝ) (hp : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hX : ∀ i ω, (X i ω).PosSemidef)
    (hE : ((1 : Matrix n n ℂ) - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω).PosSemidef)
    (htr : ∀ i, ∑ ω, p i ω * (X i ω).trace.re ≤ ε) :
    ∃ ω : ∀ i, Ω i, (∀ i, 0 < p i (ω i)) ∧ ‖∑ i, X i (ω i)‖ ≤ (1 + Real.sqrt ε) ^ 2 := by
  obtain ⟨ω, hω, h⟩ := B0076.exists_choice_posSemidef_sum n m Ω p X ε hp hp1 hX hE htr
  refine ⟨ω, hω, ?_⟩
  have hS : (∑ i, X i (ω i)).PosSemidef := posSemidef_sum _ fun i _ => hX i (ω i)
  have hD : ((1 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix n n ℂ) =
      diagonal fun _ => (((1 + Real.sqrt ε) ^ 2 : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hle : ∑ i, X i (ω i) ≤ diagonal fun _ : n => (((1 + Real.sqrt ε) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.le_iff, ← hD]
    exact h
  calc ‖∑ i, X i (ω i)‖ ≤ ‖(diagonal fun _ : n => (((1 + Real.sqrt ε) ^ 2 : ℝ) : ℂ))‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hS.nonneg
    _ = ‖fun _ : n => (((1 + Real.sqrt ε) ^ 2 : ℝ) : ℂ)‖ := l2_opNorm_diagonal _
    _ ≤ ‖(((1 + Real.sqrt ε) ^ 2 : ℝ) : ℂ)‖ := pi_norm_const_le _
    _ = (1 + Real.sqrt ε) ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

theorem cor_selection (n : Type) [Fintype n] [DecidableEq n] (m : ℕ)
    (Ω : Fin m → Type) [∀ i, Fintype (Ω i)] (p : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → Matrix n n ℂ)
    (ε : ℝ) (hp : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hX : ∀ i ω, (X i ω).PosSemidef)
    (hE : ((1 : Matrix n n ℂ) - ∑ i, ∑ ω, (p i ω : ℂ) • X i ω).PosSemidef)
    (htr : ∀ i, ∑ ω, p i ω * (X i ω).trace.re ≤ ε) :
    0 < ∑ ω ∈ Finset.univ.filter
      (fun ω : ∀ i, Ω i => ‖∑ i, X i (ω i)‖ ≤ (1 + Real.sqrt ε) ^ 2), ∏ i, p i (ω i) := by
  obtain ⟨ω, hω, hn⟩ := cor_selection_norm n m Ω p X ε hp hp1 hX hE htr
  have hpos : 0 < ∏ i, p i (ω i) := Finset.prod_pos fun i _ => hω i
  refine lt_of_lt_of_le hpos ?_
  exact Finset.single_le_sum (f := fun ω : ∀ i, Ω i => ∏ i, p i (ω i))
    (fun ω _ => Finset.prod_nonneg fun i _ => hp i (ω i))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)

end P0020Product
