module

public import P0016.Theorems
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

namespace P0016

open B0070 MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace symmDiff

variable {n : ℕ}

theorem comparison_explicit {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hρ : ρ < 1) :
    √(1 - ρ) * (noiseStability r (halfSpace u b) - noiseStability r A) ≤
      √2 * √(1 - r) * (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
  have h := thm_comparison n
  dsimp only at h
  exact h A u b r ρ hA hu hb hr hrρ hρ

theorem robust_explicit {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 20)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * (1 - ρ) *
        ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A ∧
      noiseStability ρ (halfSpace u b) - noiseStability ρ A ≤
        2 * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ∧
      (2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
          (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  have h := thm_robust n
  dsimp only at h
  exact h A u b ρ hA hA0 hA1 hu hdir hb hρ0 hρ1

theorem cor_borell {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    noiseStability ρ A ≤ noiseStability ρ (halfSpace u b) :=
  borell_noise_stability hA hu hb hρ

theorem cor_borell_profile {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    noiseStability ρ B ≤ halfSpaceNoiseStability ρ ((γ[n]).real B) :=
  noiseStability_le_halfSpaceNoiseStability hB hρ

theorem cor_halfSpace_profile {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    noiseStability ρ (halfSpace u b) =
      halfSpaceNoiseStability ρ ((γ[n]).real (halfSpace u b)) := by
  rw [noiseStability_halfSpace hu b hρ, stdGaussian_real_halfSpace hu]

theorem cor_noiseStability_halfSpace_zero {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    noiseStability ρ (halfSpace u 0) = 1 / 4 + arcsin ρ / (2 * π) := by
  have e1 : (1 : ℝ) - normalCdf 0 = normalCdf 0 := by
    rw [normalCdf_zero]
    norm_num
  rw [noiseStability_halfSpace hu 0 hρ, e1, halfSpaceNoiseStability_of_mem (normalCdf_mem_Ioo 0),
    normalQuantile_normalCdf, bivariateNormalCdf, normalCdf_zero]
  have hd : ∀ r ∈ uIcc 0 ρ,
      HasDerivAt (fun s ↦ arcsin s / (2 * π)) (bivariateNormalDensity r 0) r := by
    intro r hr
    rw [uIcc_of_le hρ.1] at hr
    have h1 : r ≠ -1 := by
      intro h
      linarith [hr.1]
    have h2 : r ≠ 1 := by
      intro h
      linarith [hr.2, hρ.2]
    convert (Real.hasDerivAt_arcsin h1 h2).div_const (2 * π) using 1
    unfold bivariateNormalDensity
    rw [show -(0 : ℝ) ^ 2 / (1 + r) = 0 by ring, Real.exp_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_bivariateNormalDensity ⟨by linarith [hρ.1], hρ.2⟩ 0), Real.arcsin_zero]
  ring

theorem cor_normalised {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hρ : ρ < 1) :
    (noiseStability r (halfSpace u b) - noiseStability r A) / √(1 - r) ≤
      √2 * ((noiseStability ρ (halfSpace u b) - noiseStability ρ A) / √(1 - ρ)) := by
  have h := comparison_explicit hA hu hb hr hrρ hρ
  have h1 : 0 < √(1 - r) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  linarith

theorem cor_deficit_eq_zero {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hρ : ρ < 1) (h0 : noiseStability ρ (halfSpace u b) = noiseStability ρ A) :
    noiseStability r (halfSpace u b) = noiseStability r A := by
  have h := comparison_explicit hA hu hb hr hrρ hρ
  have hB := cor_borell hA hu hb (ρ := r) ⟨hr, by linarith⟩
  have h2 : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  rw [h0, sub_self, mul_zero] at h
  have h3 : noiseStability r (halfSpace u b) - noiseStability r A ≤ 0 := by
    by_contra hc
    linarith [mul_pos h2 (not_le.1 hc)]
  linarith

theorem ae_eq_of_measureReal_symmDiff {A B : Set (EuclideanSpace ℝ (Fin n))}
    (h : (γ[n]).real (A ∆ B) = 0) : A =ᵐ[γ[n]] B := by
  have h' : (γ[n]) (A ∆ B) = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top _ _)
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun x hx ↦ Set.mem_symmDiff.2 (Or.inl hx)) h',
    measure_mono_null (fun x hx ↦ Set.mem_symmDiff.2 (Or.inr hx)) h'⟩

theorem cor_equality {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (noiseStability ρ (halfSpace u b) - noiseStability ρ A = 0 ↔
      (γ[n]).real (A ∆ halfSpace u b) = 0) ∧
    (∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] = 0 ↔
      (γ[n]).real (A ∆ halfSpace u b) = 0) := by
  obtain ⟨-, h2, h3⟩ := robust_explicit hA hA0 hA1 hu hdir hb hρ0 hρ1
  have hs : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  have hm : 0 < min ρ ((1 + |b|) ^ 2)⁻¹ := lt_min hρ0 (by positivity)
  have hK : 0 < (2 ^ 20 : ℝ)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ :=
    mul_pos (mul_pos (by norm_num) hs) hm
  have hd0 : 0 ≤ (γ[n]).real (A ∆ halfSpace u b) := measureReal_nonneg
  have hΔ0 : 0 ≤ noiseStability ρ (halfSpace u b) - noiseStability ρ A :=
    le_trans (mul_nonneg hK.le (sq_nonneg _)) h3
  have fwd : noiseStability ρ (halfSpace u b) - noiseStability ρ A = 0 →
      (γ[n]).real (A ∆ halfSpace u b) = 0 := by
    intro h
    by_contra hne
    have hpos : 0 < (γ[n]).real (A ∆ halfSpace u b) := lt_of_le_of_ne hd0 (Ne.symm hne)
    have := mul_pos hK (pow_pos hpos 2)
    linarith
  have bwd : (γ[n]).real (A ∆ halfSpace u b) = 0 → A =ᵐ[γ[n]] halfSpace u b :=
    ae_eq_of_measureReal_symmDiff
  refine ⟨⟨fwd, fun h ↦ ?_⟩, ⟨fun h ↦ fwd ?_, fun h ↦ ?_⟩⟩
  · rw [noiseStability_congr_ae (bwd h) ⟨by linarith, hρ1⟩, sub_self]
  · rw [h] at h2
    exact le_antisymm (by linarith) hΔ0
  · have hi := indicator_ae_eq_of_ae_eq_set (f := (1 : EuclideanSpace ℝ (Fin n) → ℝ)) (bwd h)
    calc _ = ∫ _, (0 : ℝ) ∂γ[n] := by
          refine integral_congr_ae ?_
          filter_upwards [hi] with x hx
          rw [hx, sub_self, zero_mul]
      _ = 0 := integral_zero _ _

theorem cor_eta_nonneg {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 ≤ ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] := by
  obtain ⟨-, h2, h3⟩ := robust_explicit hA hA0 hA1 hu hdir hb hρ0 hρ1
  have hK : 0 ≤ (2 ^ 20 : ℝ)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_min hρ0.le (by positivity))
  have hΔ0 := le_trans (mul_nonneg hK (sq_nonneg ((γ[n]).real (A ∆ halfSpace u b)))) h3
  linarith

theorem cor_half_param {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ) :
    (γ[n]).real (halfSpace u b) = 1 / 2 ↔ b = 0 := by
  rw [stdGaussian_real_halfSpace hu]
  constructor
  · intro h
    apply strictMono_normalCdf.injective
    rw [normalCdf_zero]
    linarith
  · rintro rfl
    rw [normalCdf_zero]
    norm_num

theorem cor_halfSpace_param_nonneg {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (h : (γ[n]).real (halfSpace u b) ≤ 1 / 2) : 0 ≤ b := by
  rw [stdGaussian_real_halfSpace hu] at h
  by_contra hb
  have hlt := strictMono_normalCdf (not_le.mp hb)
  rw [normalCdf_zero] at hlt
  linarith

theorem cor_halfSpace_param_eq {u u' : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    {b b' : ℝ} (h : (γ[n]).real (halfSpace u b) = (γ[n]).real (halfSpace u' b')) : b = b' := by
  rw [stdGaussian_real_halfSpace hu b, stdGaussian_real_halfSpace hu' b'] at h
  exact strictMono_normalCdf.injective (by linarith)

theorem cor_half {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA2 : (γ[n]).real A = 1 / 2) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 21)⁻¹ * (1 - ρ) * ∫ x, ((halfSpace u 0).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u 0).indicator 1) x ∂γ[n] ≤
        noiseStability ρ (halfSpace u 0) - noiseStability ρ A ∧
      noiseStability ρ (halfSpace u 0) - noiseStability ρ A ≤
        2 * ∫ x, ((halfSpace u 0).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u 0).indicator 1) x ∂γ[n] ∧
      (2 ^ 20)⁻¹ * √(1 - ρ) * ρ * (γ[n]).real (A ∆ halfSpace u 0) ^ 2 ≤
        noiseStability ρ (halfSpace u 0) - noiseStability ρ A := by
  have hb : (γ[n]).real (halfSpace u 0) = (γ[n]).real A := by
    rw [(cor_half_param hu 0).2 rfl, hA2]
  obtain ⟨h1, h2, h3⟩ := robust_explicit hA (by rw [hA2]; norm_num) (by rw [hA2]; norm_num) hu
    hdir hb hρ0 hρ1
  refine ⟨?_, h2, ?_⟩
  · have hm : min ((γ[n]).real A) (1 - (γ[n]).real A) = 1 / 2 := by
      rw [hA2]
      norm_num
    rw [hm, abs_zero, add_zero, inv_one, mul_one] at h1
    have e : (2 ^ 21 : ℝ)⁻¹ * (1 - ρ) = (2 ^ 20)⁻¹ * (1 / 2) * (1 - ρ) := by ring
    rw [e]
    exact h1
  · rw [abs_zero, add_zero, one_pow, inv_one, min_eq_left hρ1.le] at h3
    exact h3

theorem cor_half_explicit {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA2 : (γ[n]).real A = 1 / 2) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseStability ρ A ≤
      1 / 4 + arcsin ρ / (2 * π) -
        (2 ^ 20)⁻¹ * √(1 - ρ) * ρ * (γ[n]).real (A ∆ halfSpace u 0) ^ 2 := by
  obtain ⟨-, -, h3⟩ := cor_half hA hA2 hu hdir hρ0 hρ1
  rw [cor_noiseStability_halfSpace_zero hu ⟨hρ0.le, hρ1⟩] at h3
  linarith

theorem cor_transfer {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr0 : 0 < r) (hrρ : r ≤ ρ)
    (hρ1 : ρ < 1) :
    (2 ^ 20)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * √(1 - r) *
        √(1 - ρ) * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x ∂γ[n] ≤
      √2 * (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
  obtain ⟨h1, -, -⟩ := robust_explicit hA hA0 hA1 hu hdir hb hr0 (by linarith)
  have h2 := comparison_explicit hA hu hb hr0.le hrρ hρ1
  have hs : 0 < √(1 - r) := Real.sqrt_pos.2 (by linarith)
  have hsr : √(1 - r) * √(1 - r) = 1 - r := Real.mul_self_sqrt (by linarith)
  rw [← hsr] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (1 - ρ))
  have key : √(1 - r) * ((2 ^ 20)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) *
      (1 + |b|)⁻¹ * √(1 - r) * √(1 - ρ) *
        ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x ∂γ[n]) ≤
      √(1 - r) * (√2 * (noiseStability ρ (halfSpace u b) - noiseStability ρ A)) := by
    linarith
  exact le_of_mul_le_mul_left key hs

theorem integral_indicator_sub_mul_le {B C : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, (C.indicator 1 x - B.indicator 1 x) * ornsteinUhlenbeck ρ (C.indicator 1) x ∂γ[n] ≤
      (γ[n]).real (B ∆ C) := by
  have lC := linearGrowth_indicator hC
  have lB := linearGrowth_indicator hB
  have hpt : ∀ x, (C.indicator 1 x - B.indicator 1 x) * ornsteinUhlenbeck ρ (C.indicator 1) x ≤
      (B ∆ C).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    intro x
    have h1 := ornsteinUhlenbeck_indicator_mem_Icc hC ρ x
    rw [← abs_indicator_sub_indicator B C x]
    calc (C.indicator 1 x - B.indicator 1 x) * ornsteinUhlenbeck ρ (C.indicator 1) x
        ≤ |C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - B.indicator 1 x| *
            ornsteinUhlenbeck ρ (C.indicator 1) x :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h1.1
      _ ≤ |C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - B.indicator 1 x| * 1 :=
          mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)
      _ = _ := mul_one _
  have hi : Integrable (fun x ↦ (B ∆ C).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x)
      (γ[n]) :=
    (linearGrowth_abs_indicator_sub B C hB hC).integrable.congr
      (Filter.Eventually.of_forall fun x ↦ abs_indicator_sub_indicator B C x)
  rw [← integral_indicator_one (hB.symmDiff hC)]
  exact integral_mono ((lC.sub lB).integrable_mul
    (linearGrowth_ornsteinUhlenbeck lC (abs_le.2 hρ))) hi hpt

theorem cor_upper {B C : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hC : MeasurableSet C) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    noiseStability ρ C - noiseStability ρ B ≤
      2 * ∫ x, (C.indicator 1 x - B.indicator 1 x) *
        ornsteinUhlenbeck ρ (C.indicator 1) x ∂γ[n] := by
  rw [noiseStability_sub_noiseStability hB hC ⟨by linarith [hρ.1], hρ.2⟩]
  have := integral_mul_ornsteinUhlenbeck_nonneg
    ((linearGrowth_indicator hC).sub (linearGrowth_indicator hB)) hρ
  linarith

theorem cor_deficit_le_symmDiff {B C : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hC : MeasurableSet C) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    noiseStability ρ C - noiseStability ρ B ≤ 2 * (γ[n]).real (B ∆ C) := by
  have h1 := cor_upper hB hC hρ
  have h2 := integral_indicator_sub_mul_le hB hC (ρ := ρ) ⟨by linarith [hρ.1], hρ.2⟩
  linarith

theorem cor_spectral_gap {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : LinearGrowth h)
    (h0 : ∫ x, h x ∂γ[n] = 0) (h1 : ∀ v, ∫ x, ⟪v, x⟫ * h x ∂γ[n] = 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ x, ornsteinUhlenbeck s h x ^ 2 ∂γ[n] ≤ s ^ 4 * ∫ x, h x ^ 2 ∂γ[n] := by
  have key := integral_mul_ornsteinUhlenbeck_le_of_orthogonal hh h0 h1 (τ := s * s)
    ⟨mul_nonneg hs.1 hs.1, by nlinarith [hs.1, hs.2]⟩
  rw [integral_mul_ornsteinUhlenbeck_eq_integral_sq hh hs] at key
  calc _ ≤ (s * s) ^ 2 * ∫ x, h x ^ 2 ∂γ[n] := key
    _ = s ^ 4 * ∫ x, h x ^ 2 ∂γ[n] := by ring

theorem norm_eq_zero_of_fin_zero (x : EuclideanSpace ℝ (Fin 0)) : ‖x‖ = 0 := by
  rw [EuclideanSpace.norm_eq]
  simp

theorem cor_no_unit_vector (u : EuclideanSpace ℝ (Fin 0)) : ‖u‖ ≠ 1 := by
  rw [norm_eq_zero_of_fin_zero]
  norm_num

theorem cor_dim_pos {A : Set (EuclideanSpace ℝ (Fin n))} (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exfalso
    have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 :=
      fun x ↦ norm_eq_zero.1 (norm_eq_zero_of_fin_zero x)
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ A
    · have h1 : (γ[0]).real (univ : Set (EuclideanSpace ℝ (Fin 0))) ≤ (γ[0]).real A :=
        measureReal_mono fun x _ ↦ by
          rw [hx x]
          exact h0
      have h2 : (γ[0]).real (univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := probReal_univ
      linarith
    · have h1 : (γ[0]).real A ≤ (γ[0]).real (∅ : Set (EuclideanSpace ℝ (Fin 0))) :=
        measureReal_mono fun x hxA ↦ (h0 (by
          rw [← hx x]
          exact hxA)).elim
      have h2 : (γ[0]).real (∅ : Set (EuclideanSpace ℝ (Fin 0))) = 0 := by simp
      linarith
  · exact h

theorem cor_measure_mem_Ioo {A : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) :
    0 < (γ[n]).real A ∧ (γ[n]).real A < 1 := by
  rw [← hb]
  exact stdGaussian_real_halfSpace_mem_Ioo hu b

theorem cor_comparison_at_zero {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) :
    noiseStability 0 (halfSpace u b) - noiseStability 0 A = 0 := by
  rw [noiseStability_zero _ (measurableSet_halfSpace u b), noiseStability_zero _ hA, hb, sub_self]

theorem cor_comparison_diagonal {D ρ : ℝ} (hρ : ρ < 1) :
    √(1 - ρ) * D ≤ √2 * √(1 - ρ) * D ↔ 0 ≤ D := by
  have hs : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  have h2 : 1 < √2 := by
    have := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
    rwa [Real.sqrt_one] at this
  have hk : 0 < √(1 - ρ) * (√2 - 1) := mul_pos hs (by linarith)
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_pos hk (neg_pos.2 (not_le.1 hc))]
  · intro h
    nlinarith [mul_nonneg hk.le h]

theorem exists_unit_of_measure {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 :=
  ⟨EuclideanSpace.single (⟨0, cor_dim_pos hA0 hA1⟩ : Fin n) (1 : ℝ), by
    rw [PiLp.norm_single, norm_one]⟩

theorem cor_exists_halfSpace {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (b : ℝ), ‖u‖ = 1 ∧
      (γ[n]).real (halfSpace u b) = (γ[n]).real A ∧
      ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u := by
  have hq : 1 - (γ[n]).real A ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hH : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      (γ[n]).real (halfSpace u (normalQuantile (1 - (γ[n]).real A))) = (γ[n]).real A := by
    intro u hu
    rw [stdGaussian_real_halfSpace hu, normalCdf_normalQuantile hq]
    ring
  by_cases hv : ∫ x in A, x ∂γ[n] = 0
  · obtain ⟨u, hu⟩ := exists_unit_of_measure hA0 hA1
    exact ⟨u, _, hu, hH u hu, 0, le_rfl, by rw [hv, zero_smul]⟩
  · have hn : ‖∫ x in A, x ∂γ[n]‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hu : ‖‖∫ x in A, x ∂γ[n]‖⁻¹ • ∫ x in A, x ∂γ[n]‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    refine ⟨_, _, hu, hH _ hu, ‖∫ x in A, x ∂γ[n]‖, norm_nonneg _, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem cor_exists_robust {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (b : ℝ), ‖u‖ = 1 ∧
      (γ[n]).real (halfSpace u b) = (γ[n]).real A ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      (2 ^ 20)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * (1 - ρ) *
          ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
            ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ≤
          noiseStability ρ (halfSpace u b) - noiseStability ρ A ∧
        noiseStability ρ (halfSpace u b) - noiseStability ρ A ≤
          2 * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
            ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ∧
        (2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
            (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
          noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  obtain ⟨u, b, hu, hb, hdir⟩ := cor_exists_halfSpace hA0 hA1
  exact ⟨u, b, hu, hb, fun ρ hρ0 hρ1 ↦ robust_explicit hA hA0 hA1 hu hdir hb hρ0 hρ1⟩

theorem cor_rigidity {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseStability ρ A = halfSpaceNoiseStability ρ ((γ[n]).real A) ↔
      ∃ (u : EuclideanSpace ℝ (Fin n)) (b : ℝ), ‖u‖ = 1 ∧
        (γ[n]).real (A ∆ halfSpace u b) = 0 := by
  constructor
  · intro h
    obtain ⟨u, b, hu, hb, hdir⟩ := cor_exists_halfSpace hA0 hA1
    refine ⟨u, b, hu, (cor_equality hA hA0 hA1 hu hdir hb hρ0 hρ1).1.1 ?_⟩
    rw [cor_halfSpace_profile hu b ⟨hρ0.le, hρ1⟩, hb, h, sub_self]
  · rintro ⟨u, b, hu, hd⟩
    have hae := ae_eq_of_measureReal_symmDiff hd
    have hm : (γ[n]).real A = (γ[n]).real (halfSpace u b) := by
      rw [measureReal_def, measureReal_def, measure_congr hae]
    rw [noiseStability_congr_ae hae ⟨by linarith, hρ1⟩, cor_halfSpace_profile hu b ⟨hρ0.le, hρ1⟩,
      hm]

theorem cor_centred {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1) (hc : ∫ x in A, x ∂γ[n] = 0)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 20)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * (1 - ρ) *
        ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A ∧
      noiseStability ρ (halfSpace u b) - noiseStability ρ A ≤
        2 * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ∧
      (2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
          (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A :=
  robust_explicit hA hA0 hA1 hu ⟨0, le_rfl, by rw [hc, zero_smul]⟩ hb hρ0 hρ1

theorem cor_barycentre {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t b : ℝ}
    (hAx : ∫ x in A, x ∂γ[n] = t • u) (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) :
    phi b - t =
        ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| * |⟪u, x⟫ - b| ∂γ[n] ∧
      t ≤ phi b ∧ (t = phi b ↔ (γ[n]).real (A ∆ halfSpace u b) = 0) := by
  have e := integral_abs_indicator_sub_mul_abs hA hu hAx hb
  have hH := measurableSet_halfSpace u b
  have lf := linearGrowth_abs_indicator_sub A (halfSpace u b) hA hH
  have hint := lf.integrable_mul (linearGrowth_abs_inner_sub u b)
  have hnn : 0 ≤ fun x ↦ |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| * |⟪u, x⟫ - b| := fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hnf : 0 ≤ fun x ↦ |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| := fun x ↦ abs_nonneg _
  have hg := integral_eq_zero_iff_of_nonneg hnn hint
  have hf := integral_eq_zero_iff_of_nonneg hnf lf.integrable
  have hne : ∀ᵐ x ∂γ[n], ⟪u, x⟫ ≠ b := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using stdGaussian_inner_eq hu b
  have hind : (γ[n]).real (A ∆ halfSpace u b) =
      ∫ x, |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x|
        ∂γ[n] := by
    rw [← integral_indicator_one (hA.symmDiff hH)]
    simp_rw [abs_indicator_sub_indicator]
  refine ⟨e.symm, ?_, ?_⟩
  · have := integral_nonneg (μ := γ[n]) hnn
    linarith
  · rw [hind, hf]
    constructor
    · intro htb
      have h0 : ∫ x, |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
          A.indicator 1 x| * |⟪u, x⟫ - b| ∂γ[n] = 0 := by
        rw [e, htb, sub_self]
      filter_upwards [hg.1 h0, hne] with x hx hx'
      simp only [Pi.zero_apply] at hx ⊢
      rcases mul_eq_zero.1 hx with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 (abs_eq_zero.1 h)) hx'
    · intro h
      have h0 := hg.2 (by
        filter_upwards [h] with x hx
        simp only [Pi.zero_apply] at hx ⊢
        rw [hx, zero_mul])
      rw [e] at h0
      exact (sub_eq_zero.1 h0).symm

theorem cor_min_le_mills {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ) {a : ℝ}
    (ha : (γ[n]).real (halfSpace u b) = a) :
    min a (1 - a) ≤ 2 * phi |b| / (1 + |b|) := by
  rw [← ha, stdGaussian_real_halfSpace hu]
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    exact le_trans (min_le_left _ _) (normalCdf_neg_le_mills b hb)
  · rw [abs_of_nonpos hb]
    have h := normalCdf_neg_le_mills (-b) (by linarith)
    rw [normalCdf_neg] at h
    exact le_trans (min_le_right _ _) h

theorem cor_prefactor_le {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ) {a : ℝ}
    (ha : (γ[n]).real (halfSpace u b) = a) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    (2 ^ 20)⁻¹ * min a (1 - a) * (1 + |b|)⁻¹ * (1 - ρ) ≤
      (2 ^ 19)⁻¹ * phi |b| * ((1 + |b|) ^ 2)⁻¹ * (1 - ρ) := by
  have hm := cor_min_le_mills hu b ha
  have hx : 0 ≤ (1 + |b|)⁻¹ := inv_nonneg.2 (by positivity)
  have h1 : (2 ^ 20 : ℝ)⁻¹ * min a (1 - a) ≤ (2 ^ 20)⁻¹ * (2 * phi |b| / (1 + |b|)) :=
    mul_le_mul_of_nonneg_left hm (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hx)
    (show (0 : ℝ) ≤ 1 - ρ by linarith [hρ.2])
  refine h2.trans_eq ?_
  rw [div_eq_mul_inv, show ((1 + |b|) ^ 2)⁻¹ = (1 + |b|)⁻¹ * (1 + |b|)⁻¹ by rw [sq, mul_inv]]
  ring

theorem cor_symmDiff_le_two_min {A H : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hH : MeasurableSet H) (h : (γ[n]).real H = (γ[n]).real A) :
    (γ[n]).real (A ∆ H) ≤ 2 * min ((γ[n]).real A) (1 - (γ[n]).real A) := by
  have s1 : A ∆ H ⊆ A ∪ H := fun x hx ↦ by
    rcases Set.mem_symmDiff.1 hx with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have s2 : A ∆ H ⊆ Aᶜ ∪ Hᶜ := fun x hx ↦ by
    rcases Set.mem_symmDiff.1 hx with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inr h1
    · exact Or.inl h1
  have e1 := le_trans (measureReal_mono (μ := γ[n]) s1) (measureReal_union_le (μ := γ[n]) A H)
  have e2 := le_trans (measureReal_mono (μ := γ[n]) s2)
    (measureReal_union_le (μ := γ[n]) Aᶜ Hᶜ)
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hH] at e2
  rcases le_total ((γ[n]).real A) (1 - (γ[n]).real A) with hm | hm
  · rw [min_eq_left hm]
    linarith
  · rw [min_eq_right hm]
    linarith

theorem cor_robust_sq_le {A H : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hH : MeasurableSet H) (h : (γ[n]).real H = (γ[n]).real A) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (b : ℝ) :
    (2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ * (γ[n]).real (A ∆ H) ^ 2 ≤
      (2 ^ 18)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
        min ((γ[n]).real A) (1 - (γ[n]).real A) ^ 2 := by
  have h1 := cor_symmDiff_le_two_min hA hH h
  have h0 : 0 ≤ (γ[n]).real (A ∆ H) := measureReal_nonneg
  have h2 : (γ[n]).real (A ∆ H) ^ 2 ≤ (2 * min ((γ[n]).real A) (1 - (γ[n]).real A)) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul h1 h1 h0 (le_trans h0 h1)
  have hk : 0 ≤ (2 ^ 20 : ℝ)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_min hρ.1.le (by positivity))
  exact (mul_le_mul_of_nonneg_left h2 hk).trans_eq (by ring)

theorem cor_bivariateNormalDensity_eq_zero {r : ℝ} (hr : 1 ≤ |r|) (z : ℝ) :
    bivariateNormalDensity r z = 0 ∧ bivariateNormalDensity r z * (-(2 * z) / (1 + r)) = 0 ∧
      HasDerivAt (fun z ↦ bivariateNormalDensity r z) 0 z := by
  have h1 : 1 - r ^ 2 ≤ 0 := by
    have := (one_le_sq_iff_one_le_abs r).2 hr
    linarith
  have h0 : ∀ w, bivariateNormalDensity r w = 0 := by
    intro w
    unfold bivariateNormalDensity
    rw [Real.sqrt_eq_zero_of_nonpos h1, mul_zero, div_zero]
  have hf : (fun w ↦ bivariateNormalDensity r w) = fun _ ↦ (0 : ℝ) := funext h0
  refine ⟨h0 z, by rw [h0 z, zero_mul], ?_⟩
  rw [hf]
  exact hasDerivAt_const z 0

theorem cor_sqrt_one_sub_sq_div_one_add_eq_zero {a : ℝ} (ha : 1 ≤ |a|) :
    √(1 - a ^ 2) / (1 + a) = 0 := by
  have h1 : 1 - a ^ 2 ≤ 0 := by
    have := (one_le_sq_iff_one_le_abs a).2 ha
    linarith
  rw [Real.sqrt_eq_zero_of_nonpos h1, zero_div]

theorem cor_two_mul_normalCdf_ell_eq_one {a : ℝ} (ha : 1 ≤ |a|) (q : ℝ) :
    2 * normalCdf (√(1 - a ^ 2) / (1 + a) * normalQuantile q) = 1 ∧
      2 * (√(1 - a ^ 2) / (1 + a)) * phi (√(1 - a ^ 2) / (1 + a) * normalQuantile q) /
        phi (normalQuantile q) = 0 ∧
      HasDerivAt (fun q ↦ 2 * normalCdf (√(1 - a ^ 2) / (1 + a) * normalQuantile q)) 0 q := by
  have h0 := cor_sqrt_one_sub_sq_div_one_add_eq_zero ha
  have hf : (fun q ↦ 2 * normalCdf (√(1 - a ^ 2) / (1 + a) * normalQuantile q)) =
      fun _ ↦ (1 : ℝ) := by
    funext w
    rw [h0, zero_mul, normalCdf_zero]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, zero_mul, normalCdf_zero]
    norm_num
  · simp only [h0, mul_zero, zero_mul, zero_div]
  · rw [hf]
    exact hasDerivAt_const q 1

theorem cor_normalCdf_affine_div_zero (ρ b θ : ℝ) :
    normalCdf ((ρ * θ - b) / 0) = 1 / 2 ∧ ρ / 0 * phi ((ρ * θ - b) / 0) = 0 ∧
      HasDerivAt (fun θ ↦ normalCdf ((ρ * θ - b) / 0)) 0 θ := by
  have hf : (fun θ ↦ normalCdf ((ρ * θ - b) / 0)) = fun _ ↦ (1 / 2 : ℝ) := by
    funext w
    rw [div_zero, normalCdf_zero]
  refine ⟨by rw [div_zero, normalCdf_zero], by simp only [div_zero, zero_mul], ?_⟩
  rw [hf]
  exact hasDerivAt_const θ (1 / 2)

theorem cor_integral_gaussianReal_eq_of_not_completeSpace {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hF : ¬ CompleteSpace F) (f : ℝ → F) :
    ∫ t, f t ∂gaussianReal 0 1 = 0 ∧ ∫ t, phi t • f t = 0 :=
  ⟨integral_of_not_completeSpace hF, integral_of_not_completeSpace hF⟩

theorem cor_inner_line_eq_zero {s : ℝ} (hs : s = 1 ∨ s = -1) (y z e : EuclideanSpace ℝ (Fin n))
    (θ : ℝ) :
    s / (1 - s ^ 2) = 0 ∧ -(s ^ 2 / (1 - s ^ 2)) = 0 ∧
      ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫ = 0 ∧
      HasDerivAt (fun θ : ℝ ↦ ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫) 0 θ := by
  have h1 : 1 - s ^ 2 = 0 := by
    rcases hs with rfl | rfl <;> norm_num
  have hf : (fun θ : ℝ ↦ ⟪(s / (1 - s ^ 2)) • (z - s • (y + θ • e)), e⟫) =
      fun _ ↦ (0 : ℝ) := by
    funext w
    simp only [h1, div_zero, zero_smul, inner_zero_left]
  refine ⟨by rw [h1, div_zero], by rw [h1, div_zero, neg_zero],
    by simp only [h1, div_zero, zero_smul, inner_zero_left], ?_⟩
  rw [hf]
  exact hasDerivAt_const θ 0

theorem cor_interpolationDerivIntegrand_eq_zero {ρ s : ℝ} (h : 1 + ρ - 2 * s ^ 2 ≤ 0)
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    interpolationDerivIntegrand ρ s A y = 0 := by
  unfold interpolationDerivIntegrand
  simp only [Real.sqrt_eq_zero_of_nonpos h, mul_zero, div_zero]

theorem cor_interpolationDerivIntegrand_nonneg {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1) {ρ s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ interpolationDerivIntegrand ρ s A y := by
  by_cases h : 0 < 1 + ρ - 2 * s ^ 2
  · exact interpolationDerivIntegrand_nonneg hA hA0 hA1 hs h y
  · exact le_of_eq (cor_interpolationDerivIntegrand_eq_zero (not_lt.1 h) A y).symm

theorem cor_integral_mul_ornsteinUhlenbeck_zero {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (h0 : ∫ x, h x ∂γ[n] = 0) :
    ∫ x, h x * ornsteinUhlenbeck 0 h x ∂γ[n] = 0 := by
  simp_rw [ornsteinUhlenbeck_zero, h0, mul_zero, integral_zero]

theorem cor_spectral_at_zero {h : EuclideanSpace ℝ (Fin n) → ℝ} (h0 : ∫ x, h x ∂γ[n] = 0)
    (M : ℝ) :
    ((0 : ℝ) / 0) ^ 2 * ∫ x, h x * ornsteinUhlenbeck 0 h x ∂γ[n] = 0 ∧
      0 * M ^ 2 + ((0 : ℝ) / 0) ^ 2 * ∫ x, h x * ornsteinUhlenbeck 0 h x ∂γ[n] = 0 := by
  rw [cor_integral_mul_ornsteinUhlenbeck_zero h0]
  constructor <;> ring

theorem cor_spectral_gap_ends {h : EuclideanSpace ℝ (Fin n) → ℝ} (h0 : ∫ x, h x ∂γ[n] = 0) :
    ∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n] = 1 ^ 2 * ∫ x, h x ^ 2 ∂γ[n] ∧
      ∫ x, h x * ornsteinUhlenbeck 0 h x ∂γ[n] = 0 ∧ (0 : ℝ) ^ 2 * ∫ x, h x ^ 2 ∂γ[n] = 0 := by
  refine ⟨?_, cor_integral_mul_ornsteinUhlenbeck_zero h0, by ring⟩
  rw [ornsteinUhlenbeck_one]
  simp only [one_mul, sq]

theorem cor_mehler_affine_dim_zero (s : ℝ) :
    ((1 - s ^ 2) ^ (0 : ℕ))⁻¹ - 1 - ((0 : ℕ) : ℝ) * s ^ 2 = 0 ∧
      2 * ((0 : ℕ) : ℝ) ^ 2 * s ^ 4 = 0 := by
  constructor <;> norm_num

theorem cor_short_time_dim_zero (h : EuclideanSpace ℝ (Fin 0) → ℝ) (s : ℝ) :
    2 * ((0 : ℕ) : ℝ) * s ^ 2 ≤ 1 ∧ 2 * ((0 : ℕ) : ℝ) ^ 2 * s ^ 4 * ∫ x, h x ^ 2 ∂γ[0] = 0 := by
  constructor <;> norm_num

theorem cor_dim_zero_measure (B : Set (EuclideanSpace ℝ (Fin 0))) :
    (γ[0]).real B = 0 ∨ (γ[0]).real B = 1 := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 :=
    fun x ↦ norm_eq_zero.1 (norm_eq_zero_of_fin_zero x)
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ B
  · right
    have h1 : B = univ := Set.eq_univ_of_forall fun x ↦ by
      rw [hx x]
      exact h0
    rw [h1, probReal_univ]
  · left
    have h1 : B = ∅ := Set.eq_empty_of_forall_notMem fun x hx' ↦ h0 (by
      rw [← hx x]
      exact hx')
    rw [h1]
    simp

theorem cor_dim_zero_ornsteinUhlenbeck (A : Set (EuclideanSpace ℝ (Fin 0))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 0)) :
    ornsteinUhlenbeck s (A.indicator 1) y = 0 ∨ ornsteinUhlenbeck s (A.indicator 1) y = 1 := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 :=
    fun x ↦ norm_eq_zero.1 (norm_eq_zero_of_fin_zero x)
  have e : ornsteinUhlenbeck s (A.indicator 1) y =
      ∫ _w, A.indicator (1 : EuclideanSpace ℝ (Fin 0) → ℝ) 0 ∂γ[0] := by
    unfold ornsteinUhlenbeck
    congr 1
    funext w
    congr 1
    exact hx _
  rw [e, integral_const, probReal_univ, one_smul]
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ A
  · right
    rw [Set.indicator_of_mem h0, Pi.one_apply]
  · left
    rw [Set.indicator_of_notMem h0]

theorem cor_finrank_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : Module.finrank ℝ E = 0) :
    (∀ u : E, ‖u‖ ≠ 1) ∧
      ∀ B : Set E, (stdGaussian E).real B = 0 ∨ (stdGaussian E).real B = 1 := by
  have hx := finrank_zero_iff_forall_zero.1 hE
  refine ⟨fun u ↦ by
    rw [hx u, norm_zero]
    norm_num, fun B ↦ ?_⟩
  by_cases h0 : (0 : E) ∈ B
  · right
    have h1 : B = univ := Set.eq_univ_of_forall fun x ↦ by
      rw [hx x]
      exact h0
    rw [h1, probReal_univ]
  · left
    have h1 : B = ∅ := Set.eq_empty_of_forall_notMem fun x hx' ↦ h0 (by
      rw [← hx x]
      exact hx')
    rw [h1]
    simp

theorem cor_dim_zero_eq_zero {h : EuclideanSpace ℝ (Fin 0) → ℝ} (h0 : ∫ x, h x ∂γ[0] = 0)
    (x : EuclideanSpace ℝ (Fin 0)) : h x = 0 := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 :=
    fun x ↦ norm_eq_zero.1 (norm_eq_zero_of_fin_zero x)
  have e : ∫ x, h x ∂γ[0] = ∫ _w, h 0 ∂γ[0] := by
    congr 1
    funext w
    rw [hx w]
  rw [e, integral_const, probReal_univ, one_smul] at h0
  rw [hx x]
  exact h0

theorem cor_abs_sin_nat_mul_le (m : ℕ) (x : ℝ) : |sin (m * x)| ≤ m * |sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℝ) * x = m * x + x := by
      push_cast
      ring
    rw [e, Real.sin_add]
    calc |sin (m * x) * cos x + cos (m * x) * sin x|
        ≤ |sin (m * x) * cos x| + |cos (m * x) * sin x| := abs_add_le _ _
      _ ≤ |sin (m * x)| + |sin x| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x))
            (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
      _ ≤ m * |sin x| + |sin x| := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * |sin x| := by
          push_cast
          ring

theorem cor_one_sub_cos (x : ℝ) : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

theorem cor_sqrt_one_sub_cos_div_le (k : ℕ) (g : ℝ) :
    √(1 - cos (k * g)) / √(1 - cos g) ≤ k := by
  have key : 1 - cos (k * g) ≤ (k : ℝ) ^ 2 * (1 - cos g) := by
    rw [cor_one_sub_cos, cor_one_sub_cos, show (k : ℝ) * g / 2 = k * (g / 2) by ring]
    have h := cor_abs_sin_nat_mul_le k (g / 2)
    have h2 := mul_le_mul h h (abs_nonneg _) (le_trans (abs_nonneg _) h)
    rw [abs_mul_abs_self] at h2
    have h3 : (k * |sin (g / 2)|) * (k * |sin (g / 2)|) = (k : ℝ) ^ 2 * sin (g / 2) ^ 2 := by
      rw [← sq_abs (sin (g / 2))]
      ring
    nlinarith [h2, h3]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - cos g)) with h0 | hpos
  · rw [← h0, div_zero]
    exact Nat.cast_nonneg k
  · rw [div_le_iff₀ hpos]
    calc √(1 - cos (k * g)) ≤ √((k : ℝ) ^ 2 * (1 - cos g)) := Real.sqrt_le_sqrt key
      _ = k * √(1 - cos g) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)]

theorem cor_constant_gt :
    cos (4 * (π / 8)) = 0 ∧ (4 : ℝ) < √2 * √(1 - cos (4 * (π / 8))) / √(1 - cos (π / 8)) := by
  have hc : cos (4 * (π / 8)) = 0 := by
    rw [show 4 * (π / 8) = π / 2 by ring, Real.cos_pi_div_two]
  refine ⟨hc, ?_⟩
  rw [hc, sub_zero, Real.sqrt_one, mul_one, Real.cos_pi_div_eight]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have ht : √(2 + √2) ^ 2 = 2 + √2 := Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ √(2 + √2) := Real.sqrt_nonneg _
  have hs1 : 17 / 16 < √2 := by nlinarith [h2, h20]
  have hs2 : √2 < 3 / 2 := by nlinarith [h2, h20]
  have ht1 : 7 / 4 < √(2 + √2) := by nlinarith [ht, ht0, hs1]
  have ht2 : √(2 + √2) < 2 := by nlinarith [ht, ht0, hs2]
  have hd : √(1 - √(2 + √2) / 2) ^ 2 = 1 - √(2 + √2) / 2 := Real.sq_sqrt (by linarith)
  have hd0 : 0 < √(1 - √(2 + √2) / 2) := Real.sqrt_pos.2 (by linarith)
  rw [lt_div_iff₀ hd0]
  by_contra hc'
  rw [not_lt] at hc'
  nlinarith [mul_le_mul hc' hc' h20 (by positivity), hd, h2, ht1]

theorem cor_constant_lt :
    cos (14 * (π / 8)) ∈ Icc 0 (cos (π / 8)) ∧
      √2 * √(1 - cos (14 * (π / 8))) / √(1 - cos (π / 8)) < 14 := by
  have hc : cos (14 * (π / 8)) = √2 / 2 := by
    rw [show 14 * (π / 8) = -(π / 4) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg,
      Real.cos_pi_div_four]
  rw [hc, Real.cos_pi_div_eight]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have ht : √(2 + √2) ^ 2 = 2 + √2 := Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ √(2 + √2) := Real.sqrt_nonneg _
  have hs1 : 17 / 16 < √2 := by nlinarith [h2, h20]
  have hs2 : √2 < 3 / 2 := by nlinarith [h2, h20]
  have ht1 : 7 / 4 < √(2 + √2) := by nlinarith [ht, ht0, hs1]
  have ht2 : √(2 + √2) < 19 / 10 := by nlinarith [ht, ht0, hs2]
  have he : √(1 - √2 / 2) ^ 2 = 1 - √2 / 2 := Real.sq_sqrt (by linarith)
  have hse : (√2 * √(1 - √2 / 2)) ^ 2 = 2 - √2 := by
    rw [mul_pow, h2, he]
    ring
  have hd : √(1 - √(2 + √2) / 2) ^ 2 = 1 - √(2 + √2) / 2 := Real.sq_sqrt (by linarith)
  have hd0 : 0 < √(1 - √(2 + √2) / 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨by positivity, by linarith⟩, ?_⟩
  rw [div_lt_iff₀ hd0]
  by_contra hc'
  rw [not_lt] at hc'
  nlinarith [mul_le_mul hc' hc' (by positivity) (by positivity), hd, hse, ht2, h20]

theorem cor_integrand_comparison_pos {r s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hsr : s ^ 2 ≤ r) : 0 < r :=
  lt_of_lt_of_le (pow_pos hs.1 2) hsr

theorem cor_profile_slope_self (a q C : ℝ) :
    Ioo q q = ∅ ∧ halfSpaceNoiseStability a q - halfSpaceNoiseStability a q = 0 ∧
      C * (q - q) = 0 :=
  ⟨Set.Ioo_self q, sub_self _, by ring⟩

theorem cor_profile_slope_large_tail {b : ℝ} (hb : 1 / 8 ≤ 1 - normalCdf b) (q : ℝ) :
    2 * normalCdf (√(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2) / (1 + (4 * (1 + b) ^ 2)⁻¹) *
      normalQuantile q) ≤ 16 * (1 - normalCdf b) := by
  have := normalCdf_le_one (√(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2) / (1 + (4 * (1 + b) ^ 2)⁻¹) *
    normalQuantile q)
  linarith

theorem cor_constants_degenerate (g : ℝ) :
    √(1 - cos (((0 : ℕ) : ℝ) * g)) / √(1 - cos g) = 0 ∧
      ∀ k : ℕ, cos g = 1 → √(1 - cos (k * g)) / √(1 - cos g) = 0 :=
  ⟨by rw [Nat.cast_zero, zero_mul, Real.cos_zero, sub_self, Real.sqrt_zero, zero_div],
    fun k h ↦ by rw [h, sub_self, Real.sqrt_zero, div_zero]⟩

theorem cor_increment_crude_trivial {ρ b θ W : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW : 1 ≤ W) :
    (1 ≤ |θ - b| →
      |normalCdf ((ρ * θ - b) / √(1 - ρ ^ 2)) - normalCdf ((ρ * b - b) / √(1 - ρ ^ 2))| ≤ 1 ∧
        1 ≤ min |θ - b| W / √(1 - ρ)) ∧
    ∀ x : ℝ, normalCdf ((0 * x - b) / √(1 - 0 ^ 2)) = normalCdf (-b) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun x ↦ by simp⟩
  · have h1 := normalCdf_nonneg ((ρ * θ - b) / √(1 - ρ ^ 2))
    have h2 := normalCdf_le_one ((ρ * θ - b) / √(1 - ρ ^ 2))
    have h3 := normalCdf_nonneg ((ρ * b - b) / √(1 - ρ ^ 2))
    have h4 := normalCdf_le_one ((ρ * b - b) / √(1 - ρ ^ 2))
    rw [abs_le]
    constructor <;> linarith
  · have hs : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
    have hs1 : √(1 - ρ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    rw [le_div_iff₀ hs, one_mul]
    exact hs1.trans (le_min h hW)

theorem cor_normalCdf_affine_zero_slope (b c θ : ℝ) :
    normalCdf ((0 * θ - b) / c) = normalCdf (-b / c) := by
  rw [zero_mul, zero_sub]

theorem cor_spectral_scaled_ends (σ X M : ℝ) :
    ((0 : ℝ) / σ) ^ 2 * X = 0 ∧ (σ ≠ 0 → (σ / σ) ^ 2 * X = X) ∧
      (0 ≤ σ → X ≤ σ * M ^ 2 + X) := by
  refine ⟨by rw [zero_div]; ring, fun h ↦ by rw [div_self h]; ring, fun h ↦ ?_⟩
  have := mul_nonneg h (sq_nonneg M)
  linarith

theorem cor_mehlerKernel_zero (x z : EuclideanSpace ℝ (Fin n)) : mehlerKernel 0 x z = 1 := by
  simp [mehlerKernel]

theorem cor_mehlerKernel_dim_zero (s : ℝ) (x z : EuclideanSpace ℝ (Fin 0)) :
    mehlerKernel s x z - 1 - s * ⟪x, z⟫ = 0 := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 :=
    fun x ↦ norm_eq_zero.1 (norm_eq_zero_of_fin_zero x)
  rw [hx x, hx z]
  simp [mehlerKernel]

theorem cor_mehler_affine_at_zero (x : EuclideanSpace ℝ (Fin n)) :
    (∀ z, mehlerKernel 0 x z - 1 - 0 * ⟪x, z⟫ = 0) ∧
      ∫ z, (mehlerKernel 0 x z - 1 - 0 * ⟪x, z⟫) ^ 2 ∂γ[n] = 0 ∧
      ((√(1 - (0 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2)) ^ n)⁻¹ *
          exp ((0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) * ‖x‖ ^ 2) - 1 - (0 : ℝ) ^ 2 * ‖x‖ ^ 2 = 0 ∧
      ∫ y, (∫ z, (mehlerKernel 0 y z - 1 - 0 * ⟪y, z⟫) ^ 2 ∂γ[n]) ∂γ[n] = 0 ∧
      ((1 - (0 : ℝ) ^ 2) ^ n)⁻¹ - 1 - n * (0 : ℝ) ^ 2 = 0 ∧ 2 * (n : ℝ) ^ 2 * (0 : ℝ) ^ 4 = 0 := by
  have h0 : ∀ y z : EuclideanSpace ℝ (Fin n), mehlerKernel 0 y z - 1 - 0 * ⟪y, z⟫ = 0 :=
    fun y z ↦ by rw [cor_mehlerKernel_zero]; ring
  refine ⟨h0 x, ?_, by simp, ?_, by simp, by simp⟩
  · simp_rw [h0 x]
    simp
  · simp_rw [h0]
    simp

theorem cor_short_time_at_zero {h : EuclideanSpace ℝ (Fin n) → ℝ} (h0 : ∫ x, h x ∂γ[n] = 0) :
    ∫ x, ornsteinUhlenbeck 0 h x ^ 2 ∂γ[n] = 0 ∧
      2 * (n : ℝ) ^ 2 * (0 : ℝ) ^ 4 * ∫ x, h x ^ 2 ∂γ[n] = 0 := by
  refine ⟨?_, by ring⟩
  simp_rw [ornsteinUhlenbeck_zero, h0]
  simp

theorem cor_tensor_power_ends (h : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ) (k : ℕ) :
    (∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[n]) ^ (2 ^ 0) =
        (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n]) ^ (2 ^ 0 - 1) *
          ∫ x, h x * ornsteinUhlenbeck (τ ^ (2 ^ 0)) h x ∂γ[n] ∧
      (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n]) ^ 2 =
        (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n]) *
          ∫ x, h x * ornsteinUhlenbeck (1 * 1) h x ∂γ[n] ∧
      (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n]) ^ (2 ^ k) =
        (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n]) ^ (2 ^ k - 1) *
          ∫ x, h x * ornsteinUhlenbeck ((1 : ℝ) ^ (2 ^ k)) h x ∂γ[n] := by
  refine ⟨by simp, by rw [one_mul, sq], ?_⟩
  rw [one_pow, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]

theorem cor_tensor_power_dim_zero (h : EuclideanSpace ℝ (Fin 0) → ℝ) :
    (∀ τ : ℝ, ∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[0] = h 0 ^ 2) ∧
      (∀ τ : ℝ, (∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[0]) ^ 2 =
        (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[0]) *
          ∫ x, h x * ornsteinUhlenbeck (τ * τ) h x ∂γ[0]) ∧
      ∀ (τ : ℝ) (k : ℕ), (∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[0]) ^ (2 ^ k) =
        (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[0]) ^ (2 ^ k - 1) *
          ∫ x, h x * ornsteinUhlenbeck (τ ^ (2 ^ k)) h x ∂γ[0] := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 :=
    fun x ↦ norm_eq_zero.1 (norm_eq_zero_of_fin_zero x)
  have hT : ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 0)), ornsteinUhlenbeck τ h x = h 0 := by
    intro τ x
    have hy : ∀ y : EuclideanSpace ℝ (Fin 0), h (τ • x + √(1 - τ ^ 2) • y) = h 0 :=
      fun y ↦ congrArg h (hx _)
    unfold ornsteinUhlenbeck
    simp_rw [hy]
    rw [integral_const, probReal_univ, one_smul]
  have e : ∀ τ : ℝ, ∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[0] = h 0 ^ 2 := by
    intro τ
    have hp : ∀ x : EuclideanSpace ℝ (Fin 0), h x * ornsteinUhlenbeck τ h x = h 0 ^ 2 := by
      intro x
      rw [hT, hx x, sq]
    simp_rw [hp]
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨e, fun τ ↦ by rw [e, e, e]; ring, fun τ k ↦ ?_⟩
  rw [e, e, e, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]

theorem cor_spectral_affine_correction {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (h0 : ∫ x, f x ∂γ[n] = 0) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {M : ℝ}
    (h1 : ∀ v, ∫ x, ⟪v, x⟫ * f x ∂γ[n] = M * ⟪v, u⟫) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ)
    (hσ : σ ≤ 1) :
    ∫ x, f x * ornsteinUhlenbeck ρ f x ∂γ[n] ≤
      ρ * M ^ 2 + (ρ / σ) ^ 2 * (∫ x, f x * ornsteinUhlenbeck σ f x ∂γ[n] - σ * M ^ 2) := by
  set h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x - M * ⟪u, x⟫ with hdef
  have hl : LinearGrowth (fun x : EuclideanSpace ℝ (Fin n) ↦ M * ⟪u, x⟫) :=
    (linearGrowth_inner u).const_mul M
  have hh : LinearGrowth h := hf.sub hl
  have hii : ∀ v, ∫ x, ⟪v, x⟫ * (M * ⟪u, x⟫) ∂γ[n] = M * ⟪v, u⟫ := by
    intro v
    calc _ = M * ∫ x, ⟪v, x⟫ * ⟪u, x⟫ ∂γ[n] := by
          rw [← integral_const_mul]
          congr 1
          funext x
          ring
      _ = _ := by rw [integral_inner_mul_inner_stdGaussian]
  have h0' : ∫ x, h x ∂γ[n] = 0 := by
    simp only [hdef]
    rw [integral_sub hf.integrable hl.integrable, h0, integral_const_mul,
      integral_inner_stdGaussian]
    ring
  have h1' : ∀ v, ∫ x, ⟪v, x⟫ * h x ∂γ[n] = 0 := by
    intro v
    simp only [hdef, mul_sub]
    rw [integral_sub ((linearGrowth_inner v).integrable_mul hf)
      ((linearGrowth_inner v).integrable_mul hl), h1 v, hii v, sub_self]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hχ : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∫ x, f x * ornsteinUhlenbeck τ f x ∂γ[n] =
        ∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[n] + τ * M ^ 2 := by
    intro τ hτ
    have hτI : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
    have hτa : |τ| ≤ 1 := abs_le.2 ⟨hτI.1, hτI.2⟩
    have hfe : f = fun x ↦ h x + M * ⟪u, x⟫ := by
      funext x
      simp only [hdef]
      ring
    have hT : ∀ x, ornsteinUhlenbeck τ f x = ornsteinUhlenbeck τ h x + τ * (M * ⟪u, x⟫) := by
      intro x
      have e1 := ornsteinUhlenbeck_add hh hl τ x
      have e2 := ornsteinUhlenbeck_const_mul (fun y ↦ ⟪u, y⟫) τ M x
      rw [← hfe] at e1
      rw [e1, e2, ornsteinUhlenbeck_inner]
      ring
    have hsplit : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, LinearGrowth g →
        ∫ x, g x * ornsteinUhlenbeck τ f x ∂γ[n] =
          ∫ x, g x * ornsteinUhlenbeck τ h x ∂γ[n] + τ * M * ∫ x, ⟪u, x⟫ * g x ∂γ[n] := by
      intro g hg
      simp_rw [hT, mul_add]
      rw [integral_add (hg.integrable_mul (linearGrowth_ornsteinUhlenbeck hh hτa))
        (hg.integrable_mul (hl.const_mul τ))]
      congr 1
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    rw [hsplit f hf, h1 u, huu, integral_mul_ornsteinUhlenbeck_comm hf hh hτI, hsplit h hh,
      h1' u]
    ring
  have hρ1 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ, hρσ.trans hσ⟩
  have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hρ.trans hρσ, hσ⟩
  rw [hχ ρ hρ1, hχ σ hσ1, add_sub_cancel_right]
  have hgap := integral_mul_ornsteinUhlenbeck_le_of_le hh h0' h1' hρ hρσ hσ
  linarith

theorem cor_spectral_mean_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LinearGrowth f)
    (h0 : ∫ x, f x ∂γ[n] = 0) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {M : ℝ}
    (h1 : ∀ v, ∫ x, ⟪v, x⟫ * f x ∂γ[n] = M * ⟪v, u⟫) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x, f x * ornsteinUhlenbeck r f x ∂γ[n] ≤ r * ∫ x, f x ^ 2 ∂γ[n] := by
  have key := cor_spectral_affine_correction hf h0 hu h1 hr0 hr1 le_rfl
  rw [div_one, ornsteinUhlenbeck_one, one_mul] at key
  have hsq : ∫ x, f x * f x ∂γ[n] = ∫ x, f x ^ 2 ∂γ[n] := by simp_rw [sq]
  rw [hsq] at key
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hM : ∫ x, ⟪u, x⟫ * f x ∂γ[n] = M := by rw [h1 u, huu, mul_one]
  have hl := linearGrowth_inner (n := n) u
  have hcs := sq_integral_mul_le (by simpa only [sq] using hl.integrable_mul hl)
    (by simpa only [sq] using hf.integrable_mul hf) (hl.integrable_mul hf)
  have hi : ∫ x, ⟪u, x⟫ ^ 2 ∂γ[n] = 1 := by
    simp_rw [sq]
    rw [integral_inner_mul_inner_stdGaussian, huu]
  rw [hM, hi, one_mul] at hcs
  nlinarith [mul_nonneg (mul_nonneg hr0 (sub_nonneg.2 hr1)) (sub_nonneg.2 hcs)]

theorem cor_symmetric_barycentre {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hsym : (fun x ↦ -x) ⁻¹' A =ᵐ[γ[n]] A) : ∫ x in A, x ∂γ[n] = 0 := by
  have hm : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) (γ[n]) :=
    measurable_neg.aemeasurable
  have hg : AEStronglyMeasurable (A.indicator (fun x : EuclideanSpace ℝ (Fin n) ↦ x))
      ((γ[n]).map (fun x ↦ -x)) :=
    (measurable_id'.indicator hA).aestronglyMeasurable
  have e1 := integral_map hm hg
  rw [stdGaussian_map_neg] at e1
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n), A.indicator (fun x ↦ x) (-x) =
      -((fun x ↦ -x) ⁻¹' A).indicator (fun x ↦ x) x := by
    intro x
    by_cases hx : -x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (fun x ↦ -x) ⁻¹' A from hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ (fun x ↦ -x) ⁻¹' A from hx),
        neg_zero]
  simp_rw [hpt] at e1
  rw [integral_neg, integral_congr_ae (indicator_ae_eq_of_ae_eq_set hsym),
    integral_indicator hA] at e1
  have h2 : (2 : ℝ) • ∫ x in A, x ∂γ[n] = 0 := by
    rw [two_smul]
    nth_rw 2 [e1]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem cor_symmetric_robust {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hsym : (fun x ↦ -x) ⁻¹' A =ᵐ[γ[n]] A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 20)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * (1 - ρ) *
        ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A ∧
      noiseStability ρ (halfSpace u b) - noiseStability ρ A ≤
        2 * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ∧
      (2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
          (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A :=
  cor_centred hA hA0 hA1 (cor_symmetric_barycentre hA hsym) hu hb hρ0 hρ1

theorem cor_symmetric_symmDiff {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hsym : (fun x ↦ -x) ⁻¹' A =ᵐ[γ[n]] A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (γ[n]).real (A ∆ halfSpace u 0) = 1 / 2 := by
  have hH := measurableSet_halfSpace u 0
  have hN : ∀ S : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet S →
      (γ[n]).real ((fun x ↦ -x) ⁻¹' S) = (γ[n]).real S := by
    intro S hS
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (f := fun x : EuclideanSpace ℝ (Fin n) ↦ -x) measurable_neg hS,
      stdGaussian_map_neg]
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) ⁻¹' halfSpace u 0 = halfSpace (-u) 0 := by
    ext x
    simp only [Set.mem_preimage, halfSpace, Set.mem_ofPred_eq, inner_neg_left, inner_neg_right]
  have hc := halfSpace_neg_ae_eq_compl hu 0
  rw [neg_zero] at hc
  have e1 : (γ[n]).real (A ∩ halfSpace u 0) = (γ[n]).real (A \ halfSpace u 0) := by
    rw [← hN _ (hA.inter hH), Set.preimage_inter, hpre, measureReal_def, measureReal_def,
      measure_congr (hsym.inter hc), Set.sdiff_eq]
  have e3 : (γ[n]).real (halfSpace u 0 ∩ A) + (γ[n]).real (halfSpace u 0 \ A) =
      (γ[n]).real (halfSpace u 0) := measureReal_inter_add_sdiff hA
  rw [Set.inter_comm] at e3
  rw [(cor_half_param hu 0).2 rfl] at e3
  rw [Set.symmDiff_def, measureReal_union disjoint_sdiff_sdiff (hH.diff hA)]
  linarith

theorem cor_symmetric_half {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hsym : (fun x ↦ -x) ⁻¹' A =ᵐ[γ[n]] A) (hA2 : (γ[n]).real A = 1 / 2) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseStability ρ A ≤ 1 / 4 + arcsin ρ / (2 * π) - (2 ^ 22)⁻¹ * ρ * √(1 - ρ) := by
  obtain ⟨u, hu⟩ := exists_unit_of_measure (A := A) (by rw [hA2]; norm_num)
    (by rw [hA2]; norm_num)
  have hc := cor_symmetric_barycentre hA hsym
  have h := cor_half_explicit hA hA2 hu ⟨0, le_rfl, by rw [hc, zero_smul]⟩ hρ0 hρ1
  rw [cor_symmetric_symmDiff hA hsym hu] at h
  have e : (2 ^ 20 : ℝ)⁻¹ * √(1 - ρ) * ρ * (1 / 2) ^ 2 = (2 ^ 22)⁻¹ * ρ * √(1 - ρ) := by ring
  linarith

theorem cor_robust_distance {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (γ[n]).real (A ∆ halfSpace u b) ≤
      2 ^ 10 * (1 - ρ) ^ (-(1 / 4 : ℝ)) * max (ρ ^ (-(1 / 2 : ℝ))) (1 + |b|) *
        √(noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
  obtain ⟨-, -, h3⟩ := robust_explicit hA hA0 hA1 hu hdir hb hρ0 hρ1
  have h1ρ : 0 < 1 - ρ := by linarith
  have e1 : (1 - ρ) ^ (-(1 / 4 : ℝ)) = (√(√(1 - ρ)))⁻¹ := by
    rw [Real.rpow_neg h1ρ.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h1ρ.le]
    norm_num
  have e2 : ρ ^ (-(1 / 2 : ℝ)) = (√ρ)⁻¹ := by
    rw [Real.rpow_neg hρ0.le, ← Real.sqrt_eq_rpow]
  rw [e1, e2]
  have hs0 : 0 < √(1 - ρ) := Real.sqrt_pos.2 h1ρ
  have hq0 : 0 < √(√(1 - ρ)) := Real.sqrt_pos.2 hs0
  have hqq : √(√(1 - ρ)) ^ 2 = √(1 - ρ) := Real.sq_sqrt hs0.le
  have hp0 : 0 < √ρ := Real.sqrt_pos.2 hρ0
  have hpp : √ρ ^ 2 = ρ := Real.sq_sqrt hρ0.le
  have hB1 : 1 ≤ 1 + |b| := by linarith [abs_nonneg b]
  have hm0 : 0 < min ρ ((1 + |b|) ^ 2)⁻¹ := lt_min hρ0 (by positivity)
  have hM0 : 0 ≤ max (√ρ)⁻¹ (1 + |b|) := le_trans (by linarith) (le_max_right _ _)
  have hMm : 1 ≤ max (√ρ)⁻¹ (1 + |b|) ^ 2 * min ρ ((1 + |b|) ^ 2)⁻¹ := by
    rcases le_total ρ ((1 + |b|) ^ 2)⁻¹ with h | h
    · rw [min_eq_left h]
      have k1 : (√ρ)⁻¹ ^ 2 ≤ max (√ρ)⁻¹ (1 + |b|) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 hp0.le) (le_max_left _ _) 2
      have k2 : (√ρ)⁻¹ ^ 2 * ρ = 1 := by rw [inv_pow, hpp, inv_mul_cancel₀ hρ0.ne']
      linarith [mul_le_mul_of_nonneg_right k1 hρ0.le]
    · rw [min_eq_right h]
      have k1 : (1 + |b|) ^ 2 ≤ max (√ρ)⁻¹ (1 + |b|) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (le_max_right _ _) 2
      have k2 : (1 + |b|) ^ 2 * ((1 + |b|) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      have k3 : 0 < ((1 + |b|) ^ 2)⁻¹ := by positivity
      linarith [mul_le_mul_of_nonneg_right k1 k3.le]
  have hD0 : 0 ≤ noiseStability ρ (halfSpace u b) - noiseStability ρ A :=
    le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0.le) hm0.le)
      (sq_nonneg _)) h3
  have hd0 : 0 ≤ (γ[n]).real (A ∆ halfSpace u b) := measureReal_nonneg
  have hw : √(noiseStability ρ (halfSpace u b) - noiseStability ρ A) ^ 2 =
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := Real.sq_sqrt hD0
  have hX0 : 0 ≤ 2 ^ 10 * (√(√(1 - ρ)))⁻¹ * max (√ρ)⁻¹ (1 + |b|) *
      √(noiseStability ρ (halfSpace u b) - noiseStability ρ A) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 hq0.le)) hM0)
      (Real.sqrt_nonneg _)
  have k4 : min ρ ((1 + |b|) ^ 2)⁻¹ * (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
      2 ^ 20 * (√(1 - ρ))⁻¹ * (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
    have k5 := mul_le_mul_of_nonneg_left h3
      (show (0 : ℝ) ≤ 2 ^ 20 * (√(1 - ρ))⁻¹ from mul_nonneg (by norm_num) (inv_nonneg.2 hs0.le))
    have k6 : 2 ^ 20 * (√(1 - ρ))⁻¹ * ((2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
        (γ[n]).real (A ∆ halfSpace u b) ^ 2) =
        min ρ ((1 + |b|) ^ 2)⁻¹ * (γ[n]).real (A ∆ halfSpace u b) ^ 2 := by
      rw [show 2 ^ 20 * (√(1 - ρ))⁻¹ * ((2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
          (γ[n]).real (A ∆ halfSpace u b) ^ 2) = ((2 : ℝ) ^ 20 * (2 ^ 20)⁻¹) *
          ((√(1 - ρ))⁻¹ * √(1 - ρ)) *
          (min ρ ((1 + |b|) ^ 2)⁻¹ * (γ[n]).real (A ∆ halfSpace u b) ^ 2) by ring,
        mul_inv_cancel₀ (by norm_num), inv_mul_cancel₀ hs0.ne', one_mul, one_mul]
    linarith
  have hsq : (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
      (2 ^ 10 * (√(√(1 - ρ)))⁻¹ * max (√ρ)⁻¹ (1 + |b|) *
        √(noiseStability ρ (halfSpace u b) - noiseStability ρ A)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, inv_pow, hqq, hw]
    calc (γ[n]).real (A ∆ halfSpace u b) ^ 2
        ≤ max (√ρ)⁻¹ (1 + |b|) ^ 2 * min ρ ((1 + |b|) ^ 2)⁻¹ *
            (γ[n]).real (A ∆ halfSpace u b) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hMm
      _ = max (√ρ)⁻¹ (1 + |b|) ^ 2 *
            (min ρ ((1 + |b|) ^ 2)⁻¹ * (γ[n]).real (A ∆ halfSpace u b) ^ 2) := by ring
      _ ≤ max (√ρ)⁻¹ (1 + |b|) ^ 2 * (2 ^ 20 * (√(1 - ρ))⁻¹ *
            (noiseStability ρ (halfSpace u b) - noiseStability ρ A)) :=
          mul_le_mul_of_nonneg_left k4 (sq_nonneg _)
      _ = _ := by ring
  calc (γ[n]).real (A ∆ halfSpace u b) = √((γ[n]).real (A ∆ halfSpace u b) ^ 2) :=
        (Real.sqrt_sq hd0).symm
    _ ≤ √((2 ^ 10 * (√(√(1 - ρ)))⁻¹ * max (√ρ)⁻¹ (1 + |b|) *
        √(noiseStability ρ (halfSpace u b) - noiseStability ρ A)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq hX0

theorem cor_rotation_coefficient (k : ℕ) {g : ℝ} (h0 : 0 < k * g) (h1 : k * g ≤ π / 2) :
    (k : ℝ) < √2 * √(1 - cos (k * g)) / √(1 - cos g) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk] at h0
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hg : 0 < g := by nlinarith
  have hpi := Real.pi_le_four
  have hx0 : 0 < g / 2 := by linarith
  have hkx0 : 0 < k * (g / 2) := by nlinarith
  have hkx1 : k * (g / 2) ≤ 1 := by nlinarith
  have hxk : g / 2 ≤ k * (g / 2) := le_mul_of_one_le_left hx0.le hk1
  have hs0 : 0 < sin (g / 2) := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hsk0 : 0 < sin (k * (g / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi hkx0 (by linarith [Real.pi_pos])
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 4 / 3 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hlow := Real.sin_gt_sub_cube hkx0
  have hcube : (k * (g / 2)) ^ 3 ≤ k * (g / 2) := by
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ hkx0.le hkx1 (n := 2)) hkx0.le
    nlinarith
  have hup : k * sin (g / 2) ≤ k * (g / 2) :=
    mul_le_mul_of_nonneg_left (Real.sin_le hx0.le) (by linarith)
  have key : k * sin (g / 2) < √2 * sin (k * (g / 2)) := by
    nlinarith [mul_le_mul_of_nonneg_right hs2 hsk0.le]
  have e1 : √(1 - cos (k * g)) = √2 * sin (k * (g / 2)) := by
    rw [cor_one_sub_cos, show (k : ℝ) * g / 2 = k * (g / 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hsk0.le]
  have e2 : √(1 - cos g) = √2 * sin (g / 2) := by
    rw [cor_one_sub_cos, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs0.le]
  have hsp : 0 < √2 := by positivity
  rw [e1, e2, lt_div_iff₀ (mul_pos hsp hs0)]
  nlinarith [mul_lt_mul_of_pos_left key hsp]

end P0016
