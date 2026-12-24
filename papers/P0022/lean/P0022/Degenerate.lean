module

public import P0022.Theorems

public section

namespace P0022

open B0072

theorem cor_order_intrinsic {a : ArithmeticFunction ℂ} {m n : ℕ} {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun k => a k) s (g s / (s - 1) ^ m))
    (hhs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun k => a k) s (h s / (s - 1) ^ n))
    {z : ℂ} (hz : z ≠ 1) : analyticOrderAt g z = analyticOrderAt h z := by
  rw [← analyticOrderAt_mul_sub_one_pow hg hz n, eq_mul_pow_of_lSeriesHasSum hg hh hgs hhs,
    analyticOrderAt_mul_sub_one_pow hh hz m]

theorem cor_order_ne_top {a : ArithmeticFunction ℂ} {m : ℕ} {g : ℂ → ℂ} (ha : SelbergClass a)
    (hg : Differentiable ℂ g)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => a n) s (g s / (s - 1) ^ m)) (z : ℂ) :
    analyticOrderAt g z ≠ ⊤ := by
  obtain ⟨_G, _m, g', hFE'⟩ := ha.2.2.2
  have he := eq_mul_pow_of_lSeriesHasSum hg hFE'.1 hs hFE'.2.2.1
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z fun w => hg.analyticAt w]
  intro h0
  have h2 := congrFun he 2
  have hg2 : g 2 = 0 := congrFun h0 2
  simp only [hg2, zero_mul] at h2
  have hg'2 : g' 2 = 0 := (mul_eq_zero.mp h2.symm).resolve_right (by norm_num)
  exact div_sub_one_pow_ne_zero ha hFE' (s := 2) (by norm_num) (by simp [hg'2])

theorem cor_zeros_finite (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite :=
  zetaZeros_finite T

theorem cor_small_T (g : ℂ → ℂ) {c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    c * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ) := by
  have h1 : c * T * Real.log T ≤ 0 := by
    have h2 := Real.log_nonpos hT0 hT1
    have h3 := mul_nonneg hc.le hT0
    nlinarith
  rw [finsum_order_eq]
  exact h1.trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem cor_trivial_zero_index {s : ℂ} (hs : s.re < 0) {n : ℕ}
    (h : s = ((-(n * √2) : ℝ) : ℂ)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h, Complex.ofReal_re, h0] at hs
    simp at hs
  · exact h0

end P0022
