module

public import P0016.Counterexample

@[expose] public section

namespace P0016

open B0070 MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff

variable {n : ℕ}

theorem cor_integrand_ratio {r ρ s : ℝ} (hrρ : r ≤ ρ) (hρ : ρ < 1) (hsr : s ^ 2 ≤ r) :
    √(1 + ρ - 2 * s ^ 2) ≤ √((1 + ρ - 2 * r) / (1 - r)) * √(1 + r - 2 * s ^ 2) := by
  have h1r : 0 < 1 - r := by linarith
  rw [← Real.sqrt_mul (div_nonneg (by linarith) h1r.le)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ h1r]
  nlinarith [mul_nonneg (sub_nonneg.2 hrρ) (sub_nonneg.2 hsr)]

theorem cor_interpolationDerivIntegrand_ratio {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {r ρ s : ℝ}
    (hrρ : r ≤ ρ) (hρ : ρ < 1) (hs : s ∈ Ioo (0 : ℝ) 1) (hsr : s ^ 2 ≤ r)
    (y : EuclideanSpace ℝ (Fin n)) :
    interpolationDerivIntegrand r s A y / √((1 + ρ - 2 * r) / (1 - r)) ≤
      interpolationDerivIntegrand ρ s A y := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1 := one_sub_sq_pos hs'
  have hr0 : 0 < 1 + r - 2 * s ^ 2 := by nlinarith
  have hρ0 : 0 < 1 + ρ - 2 * s ^ 2 := by nlinarith
  have h1r : 0 < 1 - r := by linarith
  have hK1 : 0 < 1 + ρ - 2 * r := by linarith
  have hu := ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
  have hP := div_sum_sq_gradientOrnsteinUhlenbeck_le_phi hA hs y hu
  set Z := normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)
  set P := phi Z - (1 - s ^ 2) *
    (∑ i, gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i) ^ 2) /
      (s ^ 2 * phi Z)
  have hP0 : 0 ≤ P := by simp only [P]; linarith
  have hqr := Real.sqrt_pos.2 hr0
  have hqρ := Real.sqrt_pos.2 hρ0
  have hK : 0 < √((1 + ρ - 2 * r) / (1 - r)) := Real.sqrt_pos.2 (div_pos hK1 h1r)
  have hl : √(1 - ρ) / √(1 + ρ - 2 * s ^ 2) ≤ √(1 - r) / √(1 + r - 2 * s ^ 2) := by
    have a1 : √(1 - ρ) ≤ √(1 - r) := Real.sqrt_le_sqrt (by linarith)
    have a2 : √(1 + r - 2 * s ^ 2) ≤ √(1 + ρ - 2 * s ^ 2) := Real.sqrt_le_sqrt (by linarith)
    calc √(1 - ρ) / √(1 + ρ - 2 * s ^ 2) ≤ √(1 - r) / √(1 + ρ - 2 * s ^ 2) := by gcongr
      _ ≤ √(1 - r) / √(1 + r - 2 * s ^ 2) := by gcongr
  have hphi : phi (√(1 - r) / √(1 + r - 2 * s ^ 2) * Z) ≤
      phi (√(1 - ρ) / √(1 + ρ - 2 * s ^ 2) * Z) := by
    refine phi_le_phi_of_abs_le ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg (1 - ρ))
      (Real.sqrt_nonneg (1 + ρ - 2 * s ^ 2))), abs_of_nonneg (div_nonneg (Real.sqrt_nonneg (1 - r))
      (Real.sqrt_nonneg (1 + r - 2 * s ^ 2)))]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  have hq := cor_integrand_ratio hrρ hρ hsr
  unfold interpolationDerivIntegrand
  change phi (√(1 - r) / √(1 + r - 2 * s ^ 2) * Z) * P / ((1 - s ^ 2) * √(1 + r - 2 * s ^ 2)) /
      √((1 + ρ - 2 * r) / (1 - r)) ≤
    phi (√(1 - ρ) / √(1 + ρ - 2 * s ^ 2) * Z) * P / ((1 - s ^ 2) * √(1 + ρ - 2 * s ^ 2))
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hφ0 := phi_nonneg (√(1 - r) / √(1 + r - 2 * s ^ 2) * Z)
  calc phi (√(1 - r) / √(1 + r - 2 * s ^ 2) * Z) * P * ((1 - s ^ 2) * √(1 + ρ - 2 * s ^ 2))
      ≤ phi (√(1 - ρ) / √(1 + ρ - 2 * s ^ 2) * Z) * P *
          ((1 - s ^ 2) * (√((1 + ρ - 2 * r) / (1 - r)) * √(1 + r - 2 * s ^ 2))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hphi hP0) (mul_le_mul_of_nonneg_left hq h1.le)
          (by positivity) (mul_nonneg (phi_nonneg _) hP0)
    _ = _ := by ring

theorem cor_deficit_le_ratio {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hρ : ρ < 1) :
    √(1 - ρ) * (noiseStability r (halfSpace u b) - noiseStability r A) ≤
      √((1 + ρ - 2 * r) / (1 - r)) * √(1 - r) *
        (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
  have hq := stdGaussian_real_halfSpace_mem_Ioo hu b
  rw [hb] at hq
  have hH := measurableSet_halfSpace u b
  have hBρ := borell_noise_stability hA hu hb ⟨hr.trans hrρ, hρ⟩
  rcases eq_or_lt_of_le hr with h0 | h0
  · subst h0
    rw [noiseStability_zero _ hA, noiseStability_zero _ hH, hb, sub_self, mul_zero]
    have : 0 ≤ √((1 + ρ - 2 * 0) / (1 - 0)) * √(1 - 0) := by positivity
    nlinarith
  have hρ' : ρ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le h0 hrρ, hρ⟩
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨h0, lt_of_le_of_lt hrρ hρ⟩
  have h1r : 0 < 1 - r := by linarith
  have hK1 : 0 < 1 + ρ - 2 * r := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = √((1 + ρ - 2 * r) / (1 - r)) := ⟨_, rfl⟩
  have hK : 0 < K := by
    rw [hKdef]
    exact Real.sqrt_pos.2 (div_pos hK1 h1r)
  have hK' : K ≠ 0 := hK.ne'
  rw [← hKdef]
  set a := √(1 - ρ)
  set c := K * √(1 - r)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha' : a ≠ 0 := ha.ne'
  have hc1 : 0 < √(1 - r) := Real.sqrt_pos.2 (by linarith [hr'.2])
  have hc1' : √(1 - r) ≠ 0 := hc1.ne'
  have hc : 0 < c := mul_pos hK hc1
  have hsr : √r ≤ √ρ := Real.sqrt_le_sqrt hrρ
  set Θ := fun s ↦ semigroupInterpolation ρ A s / a - semigroupInterpolation r A s / c
  have hcont : ContinuousOn Θ (Icc 0 √r) := by
    have h1 := (continuousOn_semigroupInterpolation hA hq.1 hq.2 hρ').mono
      (Icc_subset_Icc le_rfl hsr)
    have h2 := continuousOn_semigroupInterpolation hA hq.1 hq.2 hr'
    exact (h1.div_const a).sub (h2.div_const c)
  have hderiv : ∀ s ∈ Ioo 0 √r, HasDerivAt Θ
      (-(2 * s * a) * (∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n]) / a -
        -(2 * s * √(1 - r)) * (∫ y, interpolationDerivIntegrand r s A y ∂γ[n]) / c) s := by
    intro s hs
    have hsρ : s ∈ Ioo 0 √ρ := ⟨hs.1, lt_of_lt_of_le hs.2 hsr⟩
    exact ((hasDerivAt_semigroupInterpolation_eq hA hq.1 hq.2 hρ' hsρ).div_const a).sub
      ((hasDerivAt_semigroupInterpolation_eq hA hq.1 hq.2 hr' hs).div_const c)
  have hanti : AntitoneOn Θ (Icc 0 √r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 √r) hcont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hderiv s hs).deriv]
      have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 (sqrt_lt_one hr')⟩
      have hsq : s ^ 2 ≤ r := by
        have := pow_le_pow_left₀ hs.1.le hs.2.le 2
        rwa [Real.sq_sqrt hr'.1.le] at this
      have hρ0 : 0 < 1 + ρ - 2 * s ^ 2 := by nlinarith
      have hr0 : 0 < 1 + r - 2 * s ^ 2 := by nlinarith
      have hI : (∫ y, interpolationDerivIntegrand r s A y ∂γ[n]) / K ≤
          ∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n] := by
        rw [← integral_div, hKdef]
        exact integral_mono ((integrable_interpolationDerivIntegrand hA hq.1 hq.2 hs1
          hr0).div_const _) (integrable_interpolationDerivIntegrand hA hq.1 hq.2 hs1 hρ0)
          fun y ↦ cor_interpolationDerivIntegrand_ratio hA hq.1 hq.2 hrρ hρ hs1 hsq y
      have e : -(2 * s * a) * (∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n]) / a -
          -(2 * s * √(1 - r)) * (∫ y, interpolationDerivIntegrand r s A y ∂γ[n]) / c =
          -(2 * s) * ((∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n]) -
            (∫ y, interpolationDerivIntegrand r s A y ∂γ[n]) / K) := by
        simp only [c]
        field_simp
        ring
      rw [e]
      have : 0 ≤ 2 * s := by linarith [hs.1]
      nlinarith
  have hmem0 : (0 : ℝ) ∈ Icc 0 √r := ⟨le_rfl, Real.sqrt_nonneg _⟩
  have hmem1 : √r ∈ Icc 0 √r := ⟨Real.sqrt_nonneg _, le_rfl⟩
  have hΘ := hanti hmem0 hmem1 (Real.sqrt_nonneg _)
  simp only [Θ] at hΘ
  rw [semigroupInterpolation_sqrt hA hr', semigroupInterpolation_zero hA,
    semigroupInterpolation_zero hA] at hΘ
  have hHρ := noiseStability_halfSpace hu b ⟨hρ'.1.le, hρ'.2⟩
  have hHr := noiseStability_halfSpace hu b ⟨hr'.1.le, hr'.2⟩
  rw [← stdGaussian_real_halfSpace hu, hb] at hHρ hHr
  rw [← hHρ, ← hHr] at hΘ
  have hmono := antitoneOn_semigroupInterpolation hA hq.1 hq.2 hρ'
    ⟨Real.sqrt_nonneg _, hsr⟩ ⟨Real.sqrt_nonneg _, le_rfl⟩ hsr
  rw [semigroupInterpolation_sqrt hA hρ'] at hmono
  have h1 : (noiseStability r (halfSpace u b) - noiseStability r A) / c ≤
      (noiseStability ρ (halfSpace u b) - noiseStability ρ A) / a := by
    have : noiseStability ρ A / a ≤ semigroupInterpolation ρ A √r / a :=
      div_le_div_of_nonneg_right hmono ha.le
    rw [sub_div, sub_div]
    linarith
  rw [div_le_div_iff₀ hc ha] at h1
  linarith

theorem cor_comparison_sharp {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hρ : ρ < 1) :
    (noiseStability r (halfSpace u b) - noiseStability r A) / √(1 - r) ≤
      √(1 + (ρ - r) / (1 - r)) *
        ((noiseStability ρ (halfSpace u b) - noiseStability ρ A) / √(1 - ρ)) := by
  have h := cor_deficit_le_ratio hA hu hb hr hrρ hρ
  have hne : (1 : ℝ) - r ≠ 0 := by
    intro h0
    linarith
  have e : 1 + (ρ - r) / (1 - r) = (1 + ρ - 2 * r) / (1 - r) := by
    rw [eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
    ring
  rw [e]
  have h1 : 0 < √(1 - r) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  linarith

theorem cor_deficit_div_monotone {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hρ : ρ < 1) :
    (noiseStability r (halfSpace u b) - noiseStability r A) / (1 - r) ≤
      (noiseStability ρ (halfSpace u b) - noiseStability ρ A) / (1 - ρ) := by
  have h := cor_deficit_le_ratio hA hu hb hr hrρ hρ
  have hB := cor_borell hA hu hb (ρ := ρ) ⟨hr.trans hrρ, hρ⟩
  have hΔ0 : 0 ≤ noiseStability ρ (halfSpace u b) - noiseStability ρ A := sub_nonneg.2 hB
  have h1r : 0 < 1 - r := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hX0 : 0 ≤ (1 + ρ - 2 * r) / (1 - r) := div_nonneg (by linarith) h1r.le
  have hK2 : √((1 + ρ - 2 * r) / (1 - r)) ^ 2 = (1 + ρ - 2 * r) / (1 - r) :=
    Real.sq_sqrt hX0
  have ha2 : √(1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt h1ρ.le
  have hc2 : √(1 - r) ^ 2 = 1 - r := Real.sq_sqrt h1r.le
  have hKac : √((1 + ρ - 2 * r) / (1 - r)) * √(1 - ρ) * √(1 - r) ≤ 1 - r := by
    have e : (√((1 + ρ - 2 * r) / (1 - r)) * √(1 - ρ) * √(1 - r)) ^ 2 =
        (1 + ρ - 2 * r) * (1 - ρ) := by
      rw [mul_pow, mul_pow, hK2, ha2, hc2, div_mul_eq_mul_div, div_mul_cancel₀ _ h1r.ne']
    have hle : (√((1 + ρ - 2 * r) / (1 - r)) * √(1 - ρ) * √(1 - r)) ^ 2 ≤ (1 - r) ^ 2 := by
      rw [e]
      nlinarith [sq_nonneg (ρ - r)]
    have h0 : 0 ≤ √((1 + ρ - 2 * r) / (1 - r)) * √(1 - ρ) * √(1 - r) := by positivity
    calc √((1 + ρ - 2 * r) / (1 - r)) * √(1 - ρ) * √(1 - r)
        = √((√((1 + ρ - 2 * r) / (1 - r)) * √(1 - ρ) * √(1 - r)) ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ ≤ √((1 - r) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 - r := Real.sqrt_sq h1r.le
  have h2 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (1 - ρ))
  have h3 := mul_le_mul_of_nonneg_right hKac hΔ0
  have h4 : √(1 - ρ) * (√(1 - ρ) * (noiseStability r (halfSpace u b) - noiseStability r A)) =
      (1 - ρ) * (noiseStability r (halfSpace u b) - noiseStability r A) := by
    rw [← mul_assoc, ← sq, ha2]
  rw [div_le_div_iff₀ h1r h1ρ]
  linarith

end P0016
