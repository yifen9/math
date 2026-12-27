module

public import P0049.Theorems

@[expose] public section

namespace P0049

open B0155 Matrix Finset SimpleGraph

noncomputable section

theorem spectralGap_eq_of_eigen {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} (hγ : 0 < γ)
    {f : Fin n → ℝ} (hf : f ≠ 0) (hfe : generator w *ᵥ f = γ • f)
    (hlow : ∀ μ : ℝ, ∀ g : Fin n → ℝ, 0 < μ → g ≠ 0 → generator w *ᵥ g = μ • g → γ ≤ μ) :
    spectralGap w = γ := by
  unfold spectralGap
  refine le_antisymm (csInf_le ⟨0, fun μ hμ => hμ.1.le⟩ ⟨hγ, f, hf, hfe⟩)
    (le_csInf ⟨γ, hγ, f, hf, hfe⟩ fun μ hμ => ?_)
  obtain ⟨hμ0, g, hg, hge⟩ := hμ
  exact hlow μ g hμ0 hg hge

theorem unitRates_eq_table {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Fin n → Fin n → ℤ) (h : ∀ i j, (if G.Adj i j then (1 : ℤ) else 0) = M i j)
    (i j : Fin n) : unitRates G i j = (M i j : ℝ) := by
  rw [unitRates_apply, ← h i j]
  split_ifs <;> simp

theorem generator_unitRates_eigen_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Fin n → Fin n → ℤ) (h : ∀ i j, (if G.Adj i j then (1 : ℤ) else 0) = M i j)
    {μ : ℝ} {g : Fin n → ℝ} (hge : generator (unitRates G) *ᵥ g = μ • g) (i : Fin n) :
    μ * g i = ∑ r, (M i r : ℝ) * (g i - g r) := by
  have hi := congrFun hge i
  rw [generator_mulVec_apply (S := Fin n) (unitRates G) g i, Pi.smul_apply, smul_eq_mul] at hi
  rw [← hi]
  exact Finset.sum_congr rfl fun r _ => by rw [unitRates_eq_table G M h]

theorem sum_sq_pos_of_ne_zero {n : ℕ} {g : Fin n → ℝ} (hg : g ≠ 0) : 0 < ∑ i, g i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
  have hi' : g i ≠ 0 := hi
  exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi')))
    (Finset.single_le_sum (fun j _ => sq_nonneg (g j)) (Finset.mem_univ i))

def cycleFourTable : Fin 4 → Fin 4 → ℤ :=
  ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]]

theorem cycleFourTable_adj :
    ∀ i j : Fin 4, (if (cycleGraph 4).Adj i j then (1 : ℤ) else 0) = cycleFourTable i j := by
  decide +kernel

def cycleFourGapVector : Fin 4 → ℤ := ![1, 0, -1, 0]

theorem cycleFourGapVector_eigen : ∀ i : Fin 4,
    ∑ r, (if (cycleGraph 4).Adj i r then cycleFourGapVector i - cycleFourGapVector r else 0) =
      2 * cycleFourGapVector i := by
  decide +kernel

theorem cycleFour_spectralGap : spectralGap cycleFourRates = 2 := by
  refine spectralGap_eq_of_eigen (f := fun i => (cycleFourGapVector i : ℝ)) (by norm_num)
    ?_ ?_ ?_
  · intro h
    have h0 := congrFun h 0
    simp [cycleFourGapVector] at h0
  · have h := generator_unitRates_mulVec_int (cycleGraph 4) cycleFourGapVector 2
      cycleFourGapVector_eigen
    rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h
    exact h
  · intro μ g hμ hg hge
    have q := generator_unitRates_eigen_apply (cycleGraph 4) cycleFourTable cycleFourTable_adj hge
    have e0 : μ * g 0 = 2 * g 0 - g 1 - g 3 := by
      have h := q 0
      simp [Fin.sum_univ_four, cycleFourTable] at h
      linarith
    have e1 : μ * g 1 = 2 * g 1 - g 0 - g 2 := by
      have h := q 1
      simp [Fin.sum_univ_four, cycleFourTable] at h
      linarith
    have e2 : μ * g 2 = 2 * g 2 - g 1 - g 3 := by
      have h := q 2
      simp [Fin.sum_univ_four, cycleFourTable] at h
      linarith
    have e3 : μ * g 3 = 2 * g 3 - g 0 - g 2 := by
      have h := q 3
      simp [Fin.sum_univ_four, cycleFourTable] at h
      linarith
    have hN := sum_sq_pos_of_ne_zero hg
    rw [Fin.sum_univ_four] at hN
    have hS : μ * (g 0 + g 1 + g 2 + g 3) = 0 := by linear_combination e0 + e1 + e2 + e3
    have hS0 : g 0 + g 1 + g 2 + g 3 = 0 := (mul_eq_zero.1 hS).resolve_left hμ.ne'
    have hQ : (μ - 2) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) =
        (g 0 - g 1 + g 2 - g 3) ^ 2 / 2 - (g 0 + g 1 + g 2 + g 3) ^ 2 / 2 := by
      linear_combination g 0 * e0 + g 1 * e1 + g 2 * e2 + g 3 * e3
    rw [hS0] at hQ
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) hN, sq_nonneg (g 0 - g 1 + g 2 - g 3)]

def prismTable : Fin 6 → Fin 6 → ℤ :=
  ![![0, 1, 1, 0, 1, 0], ![1, 0, 0, 1, 0, 1], ![1, 0, 0, 1, 1, 0], ![0, 1, 1, 0, 0, 1],
    ![1, 0, 1, 0, 0, 1], ![0, 1, 0, 1, 1, 0]]

theorem prismTable_adj :
    ∀ i j : Fin 6, (if triangularPrism.Adj i j then (1 : ℤ) else 0) = prismTable i j := by
  decide +kernel

def prismGapVector : Fin 6 → ℤ := ![1, -1, 1, -1, 1, -1]

theorem prismGapVector_eigen : ∀ i : Fin 6,
    ∑ r, (if triangularPrism.Adj i r then prismGapVector i - prismGapVector r else 0) =
      2 * prismGapVector i := by
  decide +kernel

theorem prism_spectralGap : spectralGap prismRates = 2 := by
  refine spectralGap_eq_of_eigen (f := fun i => (prismGapVector i : ℝ)) (by norm_num)
    ?_ ?_ ?_
  · intro h
    have h0 := congrFun h 0
    simp [prismGapVector] at h0
  · have h := generator_unitRates_mulVec_int triangularPrism prismGapVector 2
      prismGapVector_eigen
    rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h
    exact h
  · intro μ g hμ hg hge
    have q := generator_unitRates_eigen_apply triangularPrism prismTable prismTable_adj hge
    have e0 : μ * g 0 = 3 * g 0 - g 1 - g 2 - g 4 := by
      have h := q 0
      simp [Fin.sum_univ_six, prismTable] at h
      linarith
    have e1 : μ * g 1 = 3 * g 1 - g 0 - g 3 - g 5 := by
      have h := q 1
      simp [Fin.sum_univ_six, prismTable] at h
      linarith
    have e2 : μ * g 2 = 3 * g 2 - g 0 - g 3 - g 4 := by
      have h := q 2
      simp [Fin.sum_univ_six, prismTable] at h
      linarith
    have e3 : μ * g 3 = 3 * g 3 - g 1 - g 2 - g 5 := by
      have h := q 3
      simp [Fin.sum_univ_six, prismTable] at h
      linarith
    have e4 : μ * g 4 = 3 * g 4 - g 0 - g 2 - g 5 := by
      have h := q 4
      simp [Fin.sum_univ_six, prismTable] at h
      linarith
    have e5 : μ * g 5 = 3 * g 5 - g 1 - g 3 - g 4 := by
      have h := q 5
      simp [Fin.sum_univ_six, prismTable] at h
      linarith
    have hN := sum_sq_pos_of_ne_zero hg
    rw [Fin.sum_univ_six] at hN
    have hS : μ * (g 0 + g 1 + g 2 + g 3 + g 4 + g 5) = 0 := by
      linear_combination e0 + e1 + e2 + e3 + e4 + e5
    have hS0 : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 = 0 :=
      (mul_eq_zero.1 hS).resolve_left hμ.ne'
    have hQ : (μ - 2) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2 + g 4 ^ 2 + g 5 ^ 2) =
        ((g 0 + g 1) ^ 2 + (g 2 + g 3) ^ 2 + (g 4 + g 5) ^ 2) / 2 +
          3 * ((2 * (g 0 - g 1) - (g 2 - g 3) - (g 4 - g 5)) ^ 2 +
            (2 * (g 2 - g 3) - (g 0 - g 1) - (g 4 - g 5)) ^ 2 +
            (2 * (g 4 - g 5) - (g 0 - g 1) - (g 2 - g 3)) ^ 2) / 18 -
          (g 0 + g 1 + g 2 + g 3 + g 4 + g 5) ^ 2 / 2 := by
      linear_combination g 0 * e0 + g 1 * e1 + g 2 * e2 + g 3 * e3 + g 4 * e4 + g 5 * e5
    rw [hS0] at hQ
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) hN, sq_nonneg (g 0 + g 1), sq_nonneg (g 2 + g 3),
      sq_nonneg (g 4 + g 5), sq_nonneg (2 * (g 0 - g 1) - (g 2 - g 3) - (g 4 - g 5)),
      sq_nonneg (2 * (g 2 - g 3) - (g 0 - g 1) - (g 4 - g 5)),
      sq_nonneg (2 * (g 4 - g 5) - (g 0 - g 1) - (g 2 - g 3))]

theorem cor_spectral_gap : spectralGap cycleFourRates = 2 ∧ spectralGap prismRates = 2 :=
  ⟨cycleFour_spectralGap, prism_spectralGap⟩

end

end P0049
