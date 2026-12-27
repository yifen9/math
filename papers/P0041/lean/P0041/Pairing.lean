module

public import B0120

public section

namespace P0041

open Module B0120

theorem pairing_ineq_product {K V ι τ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] [Fintype τ] {W : ι → Submodule K V}
    {R : τ → Submodule K V} {P Q : ℕ → Submodule K V} {s u : ℕ → ℝ}
    (hP : IsHarderNarasimhanFiltration (familyDegree W) P s)
    (hQ : IsHarderNarasimhanFiltration (familyDegree R) Q u) {a b l J : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hst : ∀ U, a * familyDegree W U + b * familyDegree R U ≤ l * finrank K U)
    (hJ₁ : J ≤ (∑ t, chainPairing P s (R t)) / Fintype.card τ)
    (hJ₂ : J ≤ (∑ i, chainPairing Q u (W i)) / Fintype.card ι) (hJ : 0 ≤ J) :
    a * b * J ^ 2 ≤ (l * familyDegree W ⊤ - b * J) * (l * familyDegree R ⊤ - a * J) := by
  have hwP : ∀ j, 0 ≤ s (j + 1) - s (j + 2) := fun j => sub_nonneg.2 (hP.anti j)
  have hwQ : ∀ j, 0 ≤ u (j + 1) - u (j + 2) := fun j => sub_nonneg.2 (hQ.anti j)
  have topP : ∑ j ∈ Finset.range (finrank K V), (s (j + 1) - s (j + 2)) *
      (finrank K ↥(P (j + 1)) : ℝ) = familyDegree W ⊤ := by
    have := hP.pairing_top
    rw [hP.pairing_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  have topQ : ∑ j ∈ Finset.range (finrank K V), (u (j + 1) - u (j + 2)) *
      (finrank K ↥(Q (j + 1)) : ℝ) = familyDegree R ⊤ := by
    have := hQ.pairing_top
    rw [hQ.pairing_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  have ineqP : a * chainNormSq P s + b * ((∑ t, chainPairing P s (R t)) / Fintype.card τ) ≤
      l * familyDegree W ⊤ := by
    rw [← hP.average_pairing, hP.average_pairing_eq W, hP.average_pairing_eq R, ← topP,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hst (P (j + 1))) (hwP j)
    linarith
  have ineqQ : b * chainNormSq Q u + a * ((∑ i, chainPairing Q u (W i)) / Fintype.card ι) ≤
      l * familyDegree R ⊤ := by
    rw [← hQ.average_pairing, hQ.average_pairing_eq R, hQ.average_pairing_eq W, ← topQ,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hst (Q (j + 1))) (hwQ j)
    linarith
  have hx : (∑ t, chainPairing P s (R t)) / Fintype.card τ ≤ ∑ j ∈ Finset.range (finrank K V),
      (s (j + 1) - s (j + 2)) * chainPairing Q u (P (j + 1)) := by
    rw [hP.average_pairing_eq R]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQ.familyDegree_le _) (hwP j)
  have hcs := sq_sum_pairing_le hP.toIsFiltration u hQ.zero hQ.mono hQ.top
  have hp := chainNormSq_nonneg hP.mono s
  have hq := chainNormSq_nonneg hQ.mono u
  have hJz := hJ₁.trans hx
  have hJ2 : J ^ 2 ≤ chainNormSq P s * chainNormSq Q u :=
    (pow_le_pow_left₀ hJ hJz 2).trans hcs
  have hX : a * chainNormSq P s ≤ l * familyDegree W ⊤ - b * J := by
    have := mul_le_mul_of_nonneg_left hJ₁ hb
    linarith
  have hY : b * chainNormSq Q u ≤ l * familyDegree R ⊤ - a * J := by
    have := mul_le_mul_of_nonneg_left hJ₂ ha
    linarith
  have hX0 : 0 ≤ a * chainNormSq P s := mul_nonneg ha hp
  have hY0 : 0 ≤ b * chainNormSq Q u := mul_nonneg hb hq
  calc a * b * J ^ 2 ≤ a * b * (chainNormSq P s * chainNormSq Q u) :=
        mul_le_mul_of_nonneg_left hJ2 (mul_nonneg ha hb)
    _ = (a * chainNormSq P s) * (b * chainNormSq Q u) := by ring
    _ ≤ _ := mul_le_mul hX hY hY0 (hX0.trans hX)

end P0041
