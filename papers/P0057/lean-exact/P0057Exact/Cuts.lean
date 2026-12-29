module

public import P0057Exact.Sizes

@[expose] public section

namespace P0057Exact

open Finset Matrix B0173
open scoped ComplexOrder Kronecker

noncomputable section

theorem cor_constantRatio {M : TwoQubitMatrix} (hM : M.PosSemidef)
    (hP : ¬ ∃ P B : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P.rank = 1 ∧ B.PosSemidef ∧
      (M = P ⊗ₖ B ∨ M = B ⊗ₖ P)) :
    (∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) → (∀ i, w i i = 0) →
      ∀ θ : ℝ, 0 < θ → (∀ i j, w i j ≠ 0 → θ ≤ w i j ∧ w i j ≤ R * θ) →
        (minSparsifierSize M ε w : ℝ) ≤ C * n * Real.log (2 * n) ^ 7 / ε ^ 2) ∧
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, w i j = 0 ∨ w i j = 1) → (∀ i, w i i = 0) →
      ∀ L : Finset (Fin n), (∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) →
        (minSparsifierSize M ε w : ℝ) ≤
          D * (vertexSupport w).card * Real.log (2 * n) ^ 6 / ε ^ 2 := by
  obtain ⟨_, D, _, hD, h⟩ := directedCutBounds.1 M hM hP
  refine ⟨fun R hR => ?_, D, hD, fun n hn ε hε hε1 w hw hd L hL => ?_⟩
  · refine ⟨4 * D * (Nat.log 2 ⌊R⌋₊ + 1), by positivity, ?_⟩
    intro n hn ε hε hε1 w hw hd θ hθ hb
    have h1 := ((h n hn ε hε hε1 w hw hd).2 θ R hθ hR hb).1
    have hlog : ((Nat.log 2 n : ℝ) + 1) ≤ 2 * Real.log (2 * n) := by
      have := natLog_add_one_le (n := n) (by omega)
      push_cast at this
      exact this
    have hY : 0 ≤ D * n * Real.log (2 * n) ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) / ε ^ 2 := by
      positivity
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlog (by norm_num : (0 : ℝ) ≤ 2)) hY
    have e : 2 * Real.log (2 * n) * 2 *
        (D * n * Real.log (2 * n) ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) / ε ^ 2) =
        4 * D * (Nat.log 2 ⌊R⌋₊ + 1) * n * Real.log (2 * n) ^ 7 / ε ^ 2 := by
      ring
    linarith
  · have hw0 : ∀ i j, 0 ≤ w i j := fun i j => by
      rcases hw i j with h0 | h1
      · rw [h0]
      · rw [h1]
        exact zero_le_one
    have hb : ∀ i j, w i j ≠ 0 → 1 ≤ w i j ∧ w i j ≤ 1 * 1 := fun i j hij => by
      rcases hw i j with h0 | h1
      · exact absurd h0 hij
      · rw [h1]
        norm_num
    have h1 := ((h n hn ε hε hε1 w hw0 hd).2 1 1 one_pos le_rfl hb).2 ⟨L, hL⟩
    simpa using h1

end

end P0057Exact
