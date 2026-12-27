module

public import P0016.Corollaries

@[expose] public section

namespace P0016

open B0070 MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace symmDiff

variable {n : ℕ}

theorem integral_indicator_sub_mul_le_diff {A H : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hH : MeasurableSet H) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, (H.indicator 1 x - A.indicator 1 x) * ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ[n] ≤
      (γ[n]).real (H \ A) := by
  have lH := linearGrowth_indicator hH
  have lA := linearGrowth_indicator hA
  have hpt : ∀ x, (H.indicator 1 x - A.indicator 1 x) * ornsteinUhlenbeck ρ (H.indicator 1) x ≤
      (H \ A).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    intro x
    have h1 := ornsteinUhlenbeck_indicator_mem_Icc hH ρ x
    by_cases hxH : x ∈ H <;> by_cases hxA : x ∈ A
    · have hx : x ∉ H \ A := fun h ↦ h.2 hxA
      rw [indicator_of_mem hxH, indicator_of_mem hxA, indicator_of_notMem hx]
      simp
    · have hx : x ∈ H \ A := ⟨hxH, hxA⟩
      rw [indicator_of_mem hxH, indicator_of_notMem hxA, indicator_of_mem hx]
      simp only [Pi.one_apply, sub_zero, one_mul]
      exact h1.2
    · have hx : x ∉ H \ A := fun h ↦ hxH h.1
      rw [indicator_of_notMem hxH, indicator_of_mem hxA, indicator_of_notMem hx]
      simp only [Pi.one_apply, zero_sub, neg_one_mul, neg_nonpos]
      exact h1.1
    · have hx : x ∉ H \ A := fun h ↦ hxH h.1
      rw [indicator_of_notMem hxH, indicator_of_notMem hxA, indicator_of_notMem hx]
      simp
  have hi : Integrable (fun x ↦ (H \ A).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x)
      (γ[n]) := (integrable_const (1 : ℝ)).indicator (hH.diff hA)
  rw [← integral_indicator_one (hH.diff hA)]
  exact integral_mono ((lH.sub lA).integrable_mul
    (linearGrowth_ornsteinUhlenbeck lH (abs_le.2 hρ))) hi hpt

theorem measureReal_diff_eq_half_symmDiff {A H : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hH : MeasurableSet H) (h : (γ[n]).real A = (γ[n]).real H) :
    (γ[n]).real (H \ A) = (γ[n]).real (A ∆ H) / 2 := by
  have e1 : (γ[n]).real (A ∩ H) + (γ[n]).real (A \ H) = (γ[n]).real A :=
    measureReal_inter_add_sdiff hH
  have e2 : (γ[n]).real (H ∩ A) + (γ[n]).real (H \ A) = (γ[n]).real H :=
    measureReal_inter_add_sdiff hA
  rw [Set.inter_comm] at e2
  rw [Set.symmDiff_def, measureReal_union disjoint_sdiff_sdiff (hH.diff hA)]
  linarith

theorem cor_equal_measure_upper {A H : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hH : MeasurableSet H) (h : (γ[n]).real A = (γ[n]).real H) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ∫ x, (H.indicator 1 x - A.indicator 1 x) * ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ[n] ≤
        (γ[n]).real (H \ A) ∧
      (γ[n]).real (H \ A) = (γ[n]).real (A ∆ H) / 2 ∧
      noiseStability ρ H - noiseStability ρ A ≤ (γ[n]).real (A ∆ H) := by
  have h1 := integral_indicator_sub_mul_le_diff hA hH (ρ := ρ) ⟨by linarith [hρ.1], hρ.2⟩
  have h2 := measureReal_diff_eq_half_symmDiff hA hH h
  have h3 := cor_upper hA hH hρ
  exact ⟨h1, h2, by linarith⟩

theorem robust_constants_of_le_half {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hAh : (γ[n]).real A ≤ 1 / 2)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hAx : ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 15)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * (1 - ρ) *
        ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A ∧
      (2 ^ 18)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
          (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  have hH := measurableSet_halfSpace u b
  have hp : 1 - normalCdf b = (γ[n]).real A := by
    rw [← hb, stdGaussian_real_halfSpace hu]
  have hb0 : 0 ≤ b := by
    by_contra h
    push Not at h
    have := strictMono_normalCdf h
    rw [normalCdf_zero] at this
    linarith
  rw [abs_of_nonneg hb0, min_eq_left (by linarith)]
  have lf := (linearGrowth_indicator hH).sub (linearGrowth_indicator hA)
  have hf1 := abs_indicator_sub_indicator_le A (halfSpace u b)
  have hηe := integral_indicator_sub_mul_ornsteinUhlenbeck hA hu hb hρ0.le hρ1
  have hηle := integral_abs_mul_abs_normalCdf_le lf.1 hf1 u hb0 hρ0.le hρ1
  rw [← hηe] at hηle
  have hη0 : 0 ≤ ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] := by
    rw [hηe]
    exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hd : ∫ x, |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| ∂γ[n] = (γ[n]).real (A ∆ halfSpace u b) := by
    simp_rw [abs_indicator_sub_indicator]
    exact integral_indicator_one (hA.symmDiff hH)
  have hφ := phi_pos b
  have hmills := normalCdf_neg_le_mills b hb0
  have hs : 0 < 1 + b := by linarith
  have hd2 : (γ[n]).real (A ∆ halfSpace u b) ≤ 4 * phi b / (1 + b) := by
    have hsd : A ∆ halfSpace u b ⊆ A ∪ halfSpace u b := symmDiff_subset_union
    have h1 := (measureReal_mono hsd (measure_ne_top (γ[n]) _)).trans
      (measureReal_union_le A (halfSpace u b))
    rw [hb, ← hp] at h1
    have : 4 * phi b / (1 + b) = 2 * (2 * phi b / (1 + b)) := by ring
    linarith
  rw [← hd] at hd2
  have hd22 := sq_integral_abs_le lf.1 hf1 hu hb0 hd2
  rw [hd] at hd22
  generalize hDd : ∫ x, |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| * min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] = D at hd22 hηle
  have hD0 : 0 ≤ D := by
    rw [← hDd]
    exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by linarith))
  generalize hηd : ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] = η at hη0 hηle ⊢
  generalize hΔd : noiseStability ρ (halfSpace u b) - noiseStability ρ A = Δ
  generalize (γ[n]).real (A ∆ halfSpace u b) = d at hd22 ⊢
  generalize (γ[n]).real A = p at hp hA0 hAh ⊢
  have hφD : 0 ≤ phi b * D := mul_nonneg hφ.le hD0
  rcases le_or_gt ρ ((2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) with hsm | hlg
  · have hS := noiseStability_sub_ge_of_small hA hu ht hAx hb0 hb hρ0 hsm
    rw [hηd, hΔd, hDd] at hS
    constructor
    · have h1 : (1 + b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ (1 + b)⁻¹ := inv_nonneg.2 hs.le
      have e1 : p * (1 + b)⁻¹ ≤ 1 := by
        calc p * (1 + b)⁻¹ ≤ 1 * 1 := mul_le_mul (by linarith) h1 h2 zero_le_one
          _ = 1 := by ring
      have e2 : p * (1 + b)⁻¹ * (1 - ρ) ≤ 1 := by
        calc p * (1 + b)⁻¹ * (1 - ρ) ≤ 1 * 1 :=
            mul_le_mul e1 (by linarith) (by linarith) zero_le_one
          _ = 1 := by ring
      have e3 : 0 ≤ p * (1 + b)⁻¹ * (1 - ρ) :=
        mul_nonneg (mul_nonneg hA0.le h2) (by linarith)
      have e4 := mul_le_mul_of_nonneg_right e2 hη0
      have e5 := mul_nonneg e3 hη0
      have e6 : (2 ^ 15)⁻¹ * p * (1 + b)⁻¹ * (1 - ρ) * η =
          (2 ^ 15)⁻¹ * (p * (1 + b)⁻¹ * (1 - ρ) * η) := by ring
      rw [e6]
      linarith [hS.1]
    · have hq1 : √(1 - ρ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have hq0 : 0 ≤ √(1 - ρ) := Real.sqrt_nonneg _
      have hm0 : 0 ≤ min ρ ((1 + b) ^ 2)⁻¹ := le_min hρ0.le (by positivity)
      have e3 : √(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ ≤ ρ := by
        calc √(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ ≤ 1 * ρ :=
            mul_le_mul hq1 (min_le_left _ _) hm0 zero_le_one
          _ = ρ := one_mul ρ
      have e4 := mul_le_mul_of_nonneg_right e3 (sq_nonneg d)
      have e5 := mul_le_mul_of_nonneg_left hd22 hρ0.le
      have e6 : (2 ^ 18)⁻¹ * √(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2 =
          (2 ^ 18)⁻¹ * (√(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2) := by ring
      rw [e6]
      have e7 : 0 ≤ ρ * (phi b * D) := mul_nonneg hρ0.le hφD
      nlinarith [hS.2]
  · have hr₀ : 0 < (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹ := by positivity
    have hS := noiseStability_sub_ge_of_small hA hu ht hAx hb0 hb hr₀ le_rfl
    rw [hDd] at hS
    have hcmp := noiseStability_deficit_le hA hu hb hr₀.le hlg.le hρ1
    rw [hΔd] at hcmp
    have hΔ0 : 0 ≤ Δ := by
      have := borell_noise_stability hA hu hb ⟨hρ0.le, hρ1⟩
      linarith
    have hsq2 : √2 ≤ 283 / 200 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsqr : √(1 - (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹) ≤ 1 := Real.sqrt_le_one.2 (by
      have : 0 ≤ (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹ := hr₀.le
      linarith)
    have hc1 : √2 * √(1 - (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹) ≤ 283 / 200 := by
      calc √2 * √(1 - (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹) ≤ 283 / 200 * 1 :=
          mul_le_mul hsq2 hsqr (Real.sqrt_nonneg _) (by norm_num)
        _ = 283 / 200 := by ring
    have hc2 := mul_le_mul_of_nonneg_right hc1 hΔ0
    have hq0 : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
    have hq2 : √(1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
    generalize √(1 - ρ) = q at hcmp hq0 hq2 hηle ⊢
    have hA1 := mul_le_mul_of_nonneg_left hS.2 hq0.le
    have hs2 : 0 ≤ ((1 + b) ^ 2)⁻¹ := by positivity
    have hZ : 0 ≤ q * ((1 + b) ^ 2)⁻¹ * (phi b * D) := mul_nonneg (mul_nonneg hq0.le hs2) hφD
    have hΔZ : 200 / 283 * (127 / 256) * (2 ^ 12)⁻¹ * (q * ((1 + b) ^ 2)⁻¹ * (phi b * D)) ≤
        Δ := by
      have e : q * (127 / 256 * ((2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) * phi b * D) =
          127 / 256 * (2 ^ 12)⁻¹ * (q * ((1 + b) ^ 2)⁻¹ * (phi b * D)) := by ring
      rw [e] at hA1
      linarith
    constructor
    · have hqη : q * η ≤ D := by
        have := (le_div_iff₀ hq0).1 hηle
        linarith
      have hps : p * (1 + b)⁻¹ ≤ 2 * phi b * ((1 + b) ^ 2)⁻¹ := by
        rw [← hp]
        have h1 := mul_le_mul_of_nonneg_right hmills (inv_nonneg.2 hs.le)
        have h2 : 2 * phi b / (1 + b) * (1 + b)⁻¹ = 2 * phi b * ((1 + b) ^ 2)⁻¹ := by
          field_simp
        linarith
      have hqqη : 0 ≤ q * (q * η) := mul_nonneg hq0.le (mul_nonneg hq0.le hη0)
      have m1 := mul_le_mul_of_nonneg_right hps hqqη
      have m2 : 2 * phi b * ((1 + b) ^ 2)⁻¹ * (q * (q * η)) ≤
          2 * phi b * ((1 + b) ^ 2)⁻¹ * (q * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqη hq0.le)
          (mul_nonneg (mul_nonneg zero_le_two hφ.le) hs2)
      have e : (2 ^ 15)⁻¹ * p * (1 + b)⁻¹ * (1 - ρ) * η =
          (2 ^ 15)⁻¹ * (p * (1 + b)⁻¹ * (q * (q * η))) := by
        rw [← hq2]
        ring
      have e2 : 2 * phi b * ((1 + b) ^ 2)⁻¹ * (q * D) =
          2 * (q * ((1 + b) ^ 2)⁻¹ * (phi b * D)) := by ring
      rw [e]
      linarith
    · have hm : min ρ ((1 + b) ^ 2)⁻¹ ≤ ((1 + b) ^ 2)⁻¹ := min_le_right _ _
      have hm0 : 0 ≤ min ρ ((1 + b) ^ 2)⁻¹ := le_min hρ0.le hs2
      have m1 : q * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2 ≤ q * ((1 + b) ^ 2)⁻¹ * d ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hq0.le) (sq_nonneg d)
      have m2 : q * ((1 + b) ^ 2)⁻¹ * d ^ 2 ≤ q * ((1 + b) ^ 2)⁻¹ * (22 * phi b * D) :=
        mul_le_mul_of_nonneg_left hd22 (mul_nonneg hq0.le hs2)
      have e : (2 ^ 18)⁻¹ * q * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2 =
          (2 ^ 18)⁻¹ * (q * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2) := by ring
      have e2 : q * ((1 + b) ^ 2)⁻¹ * (22 * phi b * D) =
          22 * (q * ((1 + b) ^ 2)⁻¹ * (phi b * D)) := by ring
      rw [e]
      linarith

theorem cor_robust_constants {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 15)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * (1 - ρ) *
        ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A ∧
      (2 ^ 18)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
          (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  obtain ⟨t, ht, hAx⟩ := hdir
  rcases le_or_gt ((γ[n]).real A) (1 / 2) with hle | hgt
  · exact robust_constants_of_le_half hA hA0 hle hu ht hAx hb hρ0 hρ1
  have hH := measurableSet_halfSpace u b
  have hH' := measurableSet_halfSpace (-u) (-b)
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hAc : (γ[n]).real Aᶜ = 1 - (γ[n]).real A := probReal_compl_eq_one_sub hA
  have hAx' : ∫ x in Aᶜ, x ∂γ[n] = t • (-u) := by
    have h := integral_add_compl (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x) hA
      (IsGaussian.integrable_id (μ := γ[n]))
    rw [integral_id_stdGaussian, hAx] at h
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_right h
  have hb' : (γ[n]).real (halfSpace (-u) (-b)) = (γ[n]).real Aᶜ := by
    rw [stdGaussian_real_halfSpace hu', hAc, ← hb, stdGaussian_real_halfSpace hu, normalCdf_neg]
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1.le⟩
  have hρs : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have key := robust_constants_of_le_half hA.compl (by rw [hAc]; linarith)
    (by rw [hAc]; linarith) hu' ht hAx' hb' hρ0 hρ1
  have hΔ : noiseStability ρ (halfSpace (-u) (-b)) - noiseStability ρ Aᶜ =
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
    rw [noiseStability_congr_ae (halfSpace_neg_ae_eq_compl hu b) hρs, noiseStability_compl hH hρI,
      noiseStability_compl hA hρI, hb]
    ring
  have hae := indicator_ae_eq_of_ae_eq_set (f := (1 : EuclideanSpace ℝ (Fin n) → ℝ))
    (halfSpace_neg_ae_eq_compl hu b)
  have lH := linearGrowth_indicator hH
  have lA := linearGrowth_indicator hA
  have hη : ∫ x, ((halfSpace (-u) (-b)).indicator 1 x - Aᶜ.indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace (-u) (-b)).indicator 1) x ∂γ[n] =
      ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] := by
    have hTH := linearGrowth_ornsteinUhlenbeck lH (abs_le.2 hρI)
    calc _ = ∫ x, (((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x -
          ((halfSpace u b).indicator 1 x - A.indicator 1 x)) ∂γ[n] := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with x hx
          rw [ornsteinUhlenbeck_indicator_halfSpace_neg hu b hρs, hx]
          simp only [indicator_compl_eq_one_sub]
          ring
      _ = _ := by
          rw [integral_sub ((lH.sub lA).integrable_mul hTH) (lH.sub lA).integrable,
            integral_indicator_sub_halfSpace hA u hb, sub_zero]
  have hd : (γ[n]).real (Aᶜ ∆ halfSpace (-u) (-b)) = (γ[n]).real (A ∆ halfSpace u b) := by
    rw [← integral_indicator_one (hA.compl.symmDiff hH'),
      ← integral_indicator_one (hA.symmDiff hH)]
    simp_rw [← abs_indicator_sub_indicator]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
    simp only [indicator_compl_eq_one_sub]
    rw [show 1 - (halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (1 - A.indicator 1 x) = -((halfSpace u b).indicator 1 x - A.indicator 1 x) by ring,
      abs_neg]
  rw [hΔ, hη, hd, hAc, abs_neg, sub_sub_cancel, min_comm] at key
  exact key

theorem cor_symmetric_half_constant {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hsym : (fun x ↦ -x) ⁻¹' A =ᵐ[γ[n]] A) (hA2 : (γ[n]).real A = 1 / 2) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseStability ρ A ≤ 1 / 4 + arcsin ρ / (2 * π) - (2 ^ 20)⁻¹ * ρ * √(1 - ρ) := by
  obtain ⟨u, hu⟩ := exists_unit_of_measure (A := A) (by rw [hA2]; norm_num)
    (by rw [hA2]; norm_num)
  have hc := cor_symmetric_barycentre hA hsym
  have hb : (γ[n]).real (halfSpace u 0) = (γ[n]).real A := by
    rw [hA2]
    exact (cor_half_param hu 0).2 rfl
  have h := (cor_robust_constants hA (by rw [hA2]; norm_num) (by rw [hA2]; norm_num) hu
    ⟨0, le_rfl, by rw [hc, zero_smul]⟩ hb hρ0 hρ1).2
  rw [cor_symmetric_symmDiff hA hsym hu, cor_noiseStability_halfSpace_zero hu ⟨hρ0.le, hρ1⟩,
    abs_zero, add_zero, one_pow, inv_one, min_eq_left hρ1.le] at h
  have e : (2 ^ 18 : ℝ)⁻¹ * √(1 - ρ) * ρ * (1 / 2) ^ 2 = (2 ^ 20)⁻¹ * ρ * √(1 - ρ) := by ring
  linarith

theorem cor_deficit_integral {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (noiseStability ρ (halfSpace u b) - noiseStability ρ A) / √(1 - ρ) =
      ∫ s in (0 : ℝ)..√ρ, 2 * s * ∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n] := by
  rcases hρ0.eq_or_lt with h0 | hρ
  · subst h0
    rw [Real.sqrt_zero, intervalIntegral.integral_same,
      noiseStability_zero _ (measurableSet_halfSpace u b), noiseStability_zero _ hA, hb, sub_self,
      zero_div]
  have hρI : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ, hρ1⟩
  have hq : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  have hcont : ContinuousOn (fun s ↦ -semigroupInterpolation ρ A s) (Icc 0 √ρ) :=
    (continuousOn_semigroupInterpolation hA hA0 hA1 hρI).neg
  have hderiv : ∀ s ∈ Ioo 0 √ρ, HasDerivAt (fun s ↦ -semigroupInterpolation ρ A s)
      (√(1 - ρ) * (2 * s * ∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n])) s := by
    intro s hs
    exact (hasDerivAt_semigroupInterpolation_eq hA hA0 hA1 hρI hs).neg.congr_deriv (by ring)
  have hpos : ∀ s ∈ Ioo 0 √ρ,
      0 ≤ √(1 - ρ) * (2 * s * ∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n]) := by
    intro s hs
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 (sqrt_lt_one hρI)⟩
    have hsq : s ^ 2 ≤ ρ := by
      have := pow_le_pow_left₀ hs.1.le hs.2.le 2
      rwa [Real.sq_sqrt hρ.le] at this
    have h2 : 0 < 1 + ρ - 2 * s ^ 2 := by linarith
    exact mul_nonneg hq.le (mul_nonneg (by linarith [hs.1])
      (integral_nonneg fun y ↦ interpolationDerivIntegrand_nonneg hA hA0 hA1 hs1 h2 y))
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos
  have hII : IntervalIntegrable
      (fun s ↦ √(1 - ρ) * (2 * s * ∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n])) volume 0 √ρ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.sqrt_nonneg ρ)).2 hint
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Real.sqrt_nonneg ρ) hcont
    hderiv hII
  rw [intervalIntegral.integral_const_mul, semigroupInterpolation_sqrt hA hρI,
    semigroupInterpolation_zero hA, ← hb, ← cor_halfSpace_profile hu b ⟨hρ.le, hρ1⟩] at key
  rw [div_eq_iff hq.ne']
  linarith

end P0016
