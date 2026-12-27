module

public import P0019.ProductBasis

@[expose] public section

namespace P0019

open B0077 Matrix

theorem averageEntanglementEntropy_nonneg {n : ℕ} {D : Fin n → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : 0 ≤ averageEntanglementEntropy ψ := by
  rw [averageEntanglementEntropy]
  refine div_nonneg (Finset.sum_nonneg fun A _ =>
    vonNeumannEntropy_nonneg (posSemidef_reducedState ψ A) ?_) (by positivity)
  rw [trace_reducedState, hψ]

theorem binEntropy_add_mul_log_le {d : ℕ} (hd : 2 ≤ d) {x α : ℝ} (hx : 0 < x) (hα0 : 0 ≤ α)
    (hαx : α ≤ x) (hα1 : α < 1) :
    Real.binEntropy α + α * Real.log ((d : ℝ) - 1) ≤
      x * Real.log (2 + 500 / x) * (1 + (1 + 4 * Real.log d) / Real.log 2) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hl := Real.log_pos one_lt_two
  have hld : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hld1 : Real.log ((d : ℝ) - 1) ≤ Real.log d := Real.log_le_log (by linarith) (by linarith)
  have h500 : 0 < 500 / x := div_pos (by norm_num) hx
  have hL2 : Real.log 2 ≤ Real.log (2 + 500 / x) := Real.log_le_log (by norm_num) (by linarith)
  have hLx : -Real.log x ≤ Real.log (2 + 500 / x) := by
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.mpr hx) ?_
    have : 1 / x ≤ 500 / x := div_le_div_of_nonneg_right (by norm_num) hx.le
    rw [inv_eq_one_div]
    linarith
  have h1 : 1 + 4 * Real.log d ≤
      Real.log (2 + 500 / x) * ((1 + 4 * Real.log d) / Real.log 2) := by
    rw [mul_div_assoc', le_div_iff₀ hl, mul_comm (Real.log (2 + 500 / x))]
    exact mul_le_mul_of_nonneg_left hL2 (by linarith)
  have hR : x * Real.log (2 + 500 / x) + x * (1 + 4 * Real.log d) ≤
      x * Real.log (2 + 500 / x) * (1 + (1 + 4 * Real.log d) / Real.log 2) := by
    have h2 := mul_le_mul_of_nonneg_left h1 hx.le
    have e : x * Real.log (2 + 500 / x) * (1 + (1 + 4 * Real.log d) / Real.log 2) =
        x * Real.log (2 + 500 / x) +
          x * (Real.log (2 + 500 / x) * ((1 + 4 * Real.log d) / Real.log 2)) := by ring
    rw [e]
    linarith
  have hxL : 0 ≤ x * Real.log (2 + 500 / x) := mul_nonneg hx.le (hl.le.trans hL2)
  have hxd : 0 ≤ x * (1 + 4 * Real.log d) := mul_nonneg hx.le (by linarith)
  have hxld : 0 ≤ x * Real.log d := mul_nonneg hx.le hld
  rcases hα0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.binEntropy_zero, zero_mul, add_zero]
    linarith
  have hb : Real.binEntropy α ≤ α * (1 - Real.log α) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hα1))
    rw [Real.log_inv] at h3
    have h4 : (1 - α) * ((1 - α)⁻¹ - 1) = α := by
      rw [mul_sub, mul_inv_cancel₀ (sub_pos.mpr hα1).ne', mul_one]
      ring
    have h5 : (1 - α) * (-Real.log (1 - α)) ≤ (1 - α) * ((1 - α)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h3 (sub_pos.mpr hα1).le
    linarith
  have hdl : α * Real.log ((d : ℝ) - 1) ≤ x * Real.log d :=
    (mul_le_mul_of_nonneg_left hld1 hα0).trans (mul_le_mul_of_nonneg_right hαx hld)
  rcases le_or_gt x 1 with hx1 | hx1
  · have h6 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hpos)) hpos.le
    rw [Real.log_div hx.ne' hpos.ne'] at h6
    have h7 : α * (x / α - 1) = x - α := by
      rw [mul_sub, mul_one, mul_div_assoc', mul_comm α x, mul_div_assoc, div_self hpos.ne',
        mul_one]
    rw [h7] at h6
    have h8 : 0 ≤ (x - α) * (-Real.log x) :=
      mul_nonneg (sub_nonneg.mpr hαx) (neg_nonneg.mpr (Real.log_nonpos hx.le hx1))
    have h9 := mul_le_mul_of_nonneg_left hLx hx.le
    nlinarith
  · have h6 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at h7
    nlinarith

theorem cor_basis_entropic (n d : ℕ) (hd : 2 ≤ d) (D : Fin n → ℕ) (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d)
    (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
      (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
      (∀ x y i, (∀ j, j ≤ i → x j = y j) → u x i = u y i) ∧
      (∀ (x : ∀ i, Fin (D i)) (i : Fin n) (a b : Fin (D i)),
        star (u (Function.update x i a) i) ⬝ᵥ u (Function.update x i b) i =
          if a = b then 1 else 0) ∧
      shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
        500 * (1 + (1 + 4 * Real.log d) / Real.log 2) * averageEntanglementEntropy ψ *
          Real.logb 2 (2 + n / averageEntanglementEntropy ψ) := by
  obtain ⟨u, h1, h2, h3, hH⟩ := cor_adaptive_basis n d hd D hD ψ hψ
  refine ⟨u, h1, h2, h3, hH.trans ?_⟩
  have hE0 : 0 ≤ averageEntanglementEntropy ψ := averageEntanglementEntropy_nonneg ψ hψ
  set E := averageEntanglementEntropy ψ
  set K := 1 + (1 + 4 * Real.log d) / Real.log 2 with hKdef
  have hl := Real.log_pos one_lt_two
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 0 ≤ K := by
    have hld : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
    rw [hKdef]
    exact add_nonneg zero_le_one (div_nonneg (by linarith) hl.le)
  have h1d : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Nat.cast_zero, zero_mul, zero_div, add_zero, Real.logb_self_eq_one one_lt_two, mul_one]
    exact mul_nonneg (mul_nonneg (by norm_num) hK) hE0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases hE0.eq_or_lt with hE | hEpos
  · have hα : min (1 - 1 / (d : ℝ)) (500 * E / n) = 0 := by
      rw [← hE, mul_zero, zero_div]
      exact min_eq_right h1d
    rw [hα, ← hE]
    simp
  set x := 500 * E / n with hxdef
  have hx : 0 < x := div_pos (mul_pos (by norm_num) hEpos) hn0
  have hα0 : 0 ≤ min (1 - 1 / (d : ℝ)) x := le_min h1d hx.le
  have hα1 : min (1 - 1 / (d : ℝ)) x < 1 := by
    have : 0 < 1 / (d : ℝ) := div_pos one_pos (by linarith)
    linarith [min_le_left (1 - 1 / (d : ℝ)) x]
  have key := binEntropy_add_mul_log_le hd hx hα0 (min_le_right _ _) hα1
  have hx' : (n : ℝ) / E = 500 / x := by
    rw [hxdef, div_div_eq_mul_div, mul_div_mul_left _ _ (by norm_num : (500 : ℝ) ≠ 0)]
  have h500 : 500 * E = n * x := by
    rw [hxdef, mul_div_assoc', mul_comm (n : ℝ), mul_div_assoc, div_self hn0.ne', mul_one]
  have hRHS : 500 * K * E * Real.logb 2 (2 + n / E) =
      n * (x * Real.log (2 + 500 / x) * K) / Real.log 2 := by
    rw [Real.logb, hx', ← mul_div_assoc]
    congr 1
    linear_combination (Real.log (2 + 500 / x) * K) * h500
  rw [hRHS, Real.logb, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left key hn0.le) hl.le

def IsAdaptiveProductBasis {n : ℕ} {D : Fin n → ℕ} (u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ) :
    Prop :=
  (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
    (∀ x y i, (∀ j, j ≤ i → x j = y j) → u x i = u y i) ∧
    (∀ (x : ∀ i, Fin (D i)) (i : Fin n) (a b : Fin (D i)),
      star (u (Function.update x i a) i) ⬝ᵥ u (Function.update x i b) i =
        if a = b then 1 else 0)

noncomputable def adaptiveMeasurementEntropy {n : ℕ} {D : Fin n → ℕ}
    (ψ : (∀ i, Fin (D i)) → ℂ) : ℝ :=
  sInf {h | ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ, IsAdaptiveProductBasis u ∧
    shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) = h}

theorem cor_adaptive_measurement_entropy (n d : ℕ) (hd : 2 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    adaptiveMeasurementEntropy ψ ≤
      n * (Real.binEntropy (min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n)) /
          Real.log 2 +
        min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) *
          Real.logb 2 ((d : ℝ) - 1)) := by
  obtain ⟨u, h1, h2, h3, hH⟩ := cor_adaptive_basis n d hd D hD ψ hψ
  have hmem : shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ∈
      {h | ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ, IsAdaptiveProductBasis u ∧
        shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) = h} :=
    ⟨u, ⟨h1, h2, h3⟩, rfl⟩
  by_cases hb : BddBelow {h | ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
      IsAdaptiveProductBasis u ∧
        shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) = h}
  · exact (csInf_le hb hmem).trans hH
  · rw [adaptiveMeasurementEntropy, Real.sInf_of_not_bddBelow hb]
    have hE0 := averageEntanglementEntropy_nonneg ψ hψ
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1d : 0 ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have hα0 : 0 ≤ min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) :=
      le_min h1d (div_nonneg (mul_nonneg (by norm_num) hE0) (Nat.cast_nonneg _))
    have hd0 : 0 ≤ 1 / (d : ℝ) := by positivity
    have hα1 : min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) ≤ 1 :=
      (min_le_left _ _).trans (by linarith)
    have hl := Real.log_pos one_lt_two
    have hb0 := Real.binEntropy_nonneg hα0 hα1
    have hlog : 0 ≤ Real.logb 2 ((d : ℝ) - 1) := Real.logb_nonneg one_lt_two (by linarith)
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg hb0 hl.le) (mul_nonneg hα0 hlog))

theorem cor_basis_entropic_trivial (n d : ℕ) (hd : 2 ≤ d) (D : Fin n → ℕ)
    (hD : ∀ i, 1 ≤ D i ∧ D i ≤ d) (ψ : (∀ i, Fin (D i)) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hE : (n : ℝ) / 2000 ≤ averageEntanglementEntropy ψ) :
    (n : ℝ) * Real.logb 2 d ≤
        500 * (1 + (1 + 4 * Real.log d) / Real.log 2) * averageEntanglementEntropy ψ *
          Real.logb 2 (2 + n / averageEntanglementEntropy ψ) ∧
    ∀ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
      (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) →
      shannonEntropy (fun x => ‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
        500 * (1 + (1 + 4 * Real.log d) / Real.log 2) * averageEntanglementEntropy ψ *
          Real.logb 2 (2 + n / averageEntanglementEntropy ψ) := by
  have hE0 : 0 ≤ averageEntanglementEntropy ψ := averageEntanglementEntropy_nonneg ψ hψ
  set E := averageEntanglementEntropy ψ
  have hl := Real.log_pos one_lt_two
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.logb 2 d := Real.logb_nonneg one_lt_two (by linarith)
  have hKL : 4 * Real.logb 2 d ≤ 1 + (1 + 4 * Real.log d) / Real.log 2 := by
    have e : 1 + (1 + 4 * Real.log d) / Real.log 2 =
        4 * Real.logb 2 d + (1 + 1 / Real.log 2) := by
      rw [Real.logb]
      ring
    rw [e]
    have : 0 < 1 / Real.log 2 := div_pos one_pos hl
    linarith
  have hlg : 1 ≤ Real.logb 2 (2 + n / E) := by
    have hnE : (0 : ℝ) ≤ n / E := div_nonneg (Nat.cast_nonneg n) hE0
    have hle : (2 : ℝ) ≤ 2 + n / E := by linarith
    have h22 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
    have := Real.logb_le_logb_of_le one_lt_two two_pos hle
    linarith
  have hbound : (n : ℝ) * Real.logb 2 d ≤
      500 * (1 + (1 + 4 * Real.log d) / Real.log 2) * E * Real.logb 2 (2 + n / E) := by
    have h1 : (n : ℝ) * Real.logb 2 d ≤ 2000 * Real.logb 2 d * E := by
      have := mul_le_mul_of_nonneg_left hE hL
      linarith
    have h2 : 2000 * Real.logb 2 d * E ≤
        500 * (1 + (1 + 4 * Real.log d) / Real.log 2) * E := by
      have := mul_le_mul_of_nonneg_right hKL hE0
      linarith
    have hK0 : 0 ≤ 500 * (1 + (1 + 4 * Real.log d) / Real.log 2) * E :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE0
    have h3 := mul_le_mul_of_nonneg_left hlg hK0
    linarith
  exact ⟨hbound, fun u hu => (cor_shannon_le n d D hD ψ hψ u hu).trans hbound⟩

end P0019
