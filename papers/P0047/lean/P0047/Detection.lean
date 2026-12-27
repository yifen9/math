module

public import P0047.Theorems
public import P0047.Classification

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped ENNReal Topology

theorem two_point_outside (a b h c D : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : |h| < b)
    (he : 2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b))
    (hW : ∀ s t, s ≤ c → c ≤ t → cdfDifference b h t - cdfDifference b h s ≤ D)
    (hc : c < negativeRoot b h ∨ positiveRoot b h < c) : minimalMixtureDistance a ≤ D :=
  two_point_outside_of_gt_positiveRoot
    (fun _ _ _ _ _ ha hb hh he hc hW ↦ two_point_of_gt_positiveRoot ha hb hh he hc hW)
    a b h c D ha hb hh he hW hc

theorem detection_lower_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Fin 2} {X G : Ω → EuclideanSpace ℝ (Fin d)} {a : ℝ}
    (hB : Measurable B) (hX : Measurable X) (hG : Measurable G) (h0 : P (B ⁻¹' {0}) = 2⁻¹)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (ha : 0 < a)
    (hTV : totalVariation ((cond P (B ⁻¹' {0})).map (X + G)) ((cond P (B ⁻¹' {1})).map (X + G)) =
      2 * cdf (gaussianReal 0 1) a - 1) :
    minimalMixtureDistance a ≤
      totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  detection_lower_bound_of_outside two_point_outside hB hX hG h0 hGlaw hind ha hTV

theorem cdfDifference_le_mixtureDistance (a h x : ℝ) :
    cdfDifference a h x ≤ mixtureDistance a h := by
  have hgi := integrable_normalPDF_one_sub a h
  rw [mixtureDistance_eq_integral_max]
  have e : cdfDifference a h x = ∫ y in Iic x, normalPDF y * (1 - mixtureDensity a h y) := by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ ↦ hasDerivAt_cdfDifference a h y)
      hgi.integrableOn (tendsto_cdfDifference_atBot a h), sub_zero]
  rw [e, ← integral_indicator measurableSet_Iic]
  refine integral_mono (hgi.indicator measurableSet_Iic) hgi.pos_part fun y ↦ ?_
  by_cases hy : y ∈ Iic x
  · rw [indicator_of_mem hy]
    exact le_max_left _ _
  · rw [indicator_of_notMem hy]
    exact le_max_right _ _

theorem tendsto_minimalMixtureDistance_atTop :
    Tendsto minimalMixtureDistance atTop (𝓝 (1 / 2)) := by
  have hup : ∀ a, 0 < a → minimalMixtureDistance a ≤ 1 / 2 := fun a ha ↦
    (minimalMixtureDistance_le_normalCDF ha).trans (by linarith [normalCDF_lt_one a])
  have hlow : ∀ a, 0 < a → 3 / 2 * normalCDF (a / 2) - 1 ≤ minimalMixtureDistance a := by
    intro a ha
    obtain ⟨h, hh, hmin⟩ := exists_mixtureDistance_eq_min ha
    rw [← hmin]
    refine le_trans ?_ (cdfDifference_le_mixtureDistance a h (a / 2))
    unfold cdfDifference
    have h1 : normalCDF (a / 2 - (h + a)) ≤ normalCDF (-(a / 2)) :=
      strictMono_normalCDF.monotone (by linarith [hh.1])
    have h2 := normalCDF_lt_one (a / 2 - (h - a))
    rw [normalCDF_neg] at h1
    linarith
  have hl : Tendsto (fun a ↦ 3 / 2 * normalCDF (a / 2) - 1) atTop (𝓝 (1 / 2)) := by
    have := ((tendsto_normalCDF_atTop.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul (3 / 2)).sub_const 1
    convert this using 2 <;> norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with a ha using hlow a ha
  · filter_upwards [eventually_gt_atTop 0] with a ha using hup a ha

theorem exists_second_difference_eq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∃ ζ ∈ Ioo (c - a) (c + a),
      2 * normalCDF c - normalCDF (c - a) - normalCDF (c + a) = a ^ 2 * (ζ * normalPDF ζ) := by
  have hd : ∀ t, HasDerivAt (fun t ↦ normalCDF (c + t) + normalCDF (c - t))
      (normalPDF (c + t) - normalPDF (c - t)) t := by
    intro t
    have h1 := (hasDerivAt_normalCDF (c + t)).comp_const_add c t
    have h2 := (hasDerivAt_normalCDF (c - t)).comp_const_sub c t
    exact (h1.add h2).congr_deriv (by ring)
  have hg : ∀ t, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨η, hη, hη'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t ↦ normalCDF (c + t) + normalCDF (c - t)) (fun t ↦ normalPDF (c + t) - normalPDF (c - t))
    ha (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
    (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t) (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hg t)
  have hη0 : 0 < η := hη.1
  obtain ⟨ζ, hζ, hζ'⟩ := exists_hasDerivAt_eq_slope normalPDF (fun x ↦ -(x * normalPDF x))
    (by linarith : c - η < c + η) continuous_normalPDF.continuousOn
    (fun x _ ↦ hasDerivAt_normalPDF x)
  refine ⟨ζ, ⟨by linarith [hζ.1, hη.2], by linarith [hζ.2, hη.2]⟩, ?_⟩
  simp only [add_zero, sub_zero] at hη'
  rw [show c + η - (c - η) = 2 * η by ring, eq_div_iff (mul_pos two_pos hη0).ne'] at hζ'
  have e : (2 * normalCDF c - normalCDF (c - a) - normalCDF (c + a)) * (2 * η) =
      a ^ 2 * (ζ * normalPDF ζ) * (2 * η) := by
    linear_combination hη' + a ^ 2 * hζ'
  exact mul_right_cancel₀ (mul_pos two_pos hη0).ne' e

theorem mixtureDensity_zero_eq (a x : ℝ) :
    mixtureDensity a 0 x = cosh (a * x) * exp (-(a ^ 2 / 2)) := by
  unfold mixtureDensity
  rw [cosh_eq, show (0 + a) * x - (0 + a) ^ 2 / 2 = a * x + -(a ^ 2 / 2) by ring,
    show (0 - a) * x - (0 - a) ^ 2 / 2 = -(a * x) + -(a ^ 2 / 2) by ring, exp_add, exp_add]
  ring

theorem one_add_sq_div_two_le_cosh {y : ℝ} (hy : 0 ≤ y) : 1 + y ^ 2 / 2 ≤ cosh y := by
  have h := cosh_two_mul (y / 2)
  rw [show 2 * (y / 2) = y by ring, cosh_sq'] at h
  have hs : y / 2 ≤ sinh (y / 2) := self_le_sinh_iff.2 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : 0 ≤ sinh (y / 2) + y / 2)]

theorem positiveRoot_zero_bounds {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    1 ≤ positiveRoot a 0 ∧ positiveRoot a 0 ≤ 1 + a ^ 2 / 4 := by
  have hh : |(0 : ℝ)| < a := by rwa [abs_zero]
  obtain ⟨hs, hs1⟩ := positiveRoot_spec ha hh
  have hc : cosh (a * positiveRoot a 0) = exp (a ^ 2 / 2) := by
    calc cosh (a * positiveRoot a 0)
        = cosh (a * positiveRoot a 0) * exp (-(a ^ 2 / 2)) * exp (a ^ 2 / 2) := by
          rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ = exp (a ^ 2 / 2) := by rw [← mixtureDensity_zero_eq, hs1, one_mul]
  constructor
  · have h1 : exp (a ^ 2 / 2) ≤ exp ((a * positiveRoot a 0) ^ 2 / 2) := by
      rw [← hc]
      exact cosh_le_exp_half_sq _
    have h2 : a ^ 2 / 2 ≤ (a * positiveRoot a 0) ^ 2 / 2 := exp_le_exp.1 h1
    have h3 : 1 ≤ positiveRoot a 0 ^ 2 := by nlinarith [mul_pos ha ha]
    nlinarith
  · by_contra hlt
    push Not at hlt
    have hlt1 := mixtureDensity_lt_one_of_lt_positiveRoot ha hh (by positivity) hlt
    rw [mixtureDensity_zero_eq] at hlt1
    have hy := one_add_sq_div_two_le_cosh (y := a * (1 + a ^ 2 / 4))
      (mul_nonneg ha.le (by positivity))
    have he := abs_exp_sub_one_sub_id_le (x := a ^ 2 / 2)
      (by rw [abs_of_nonneg (by positivity)]; nlinarith)
    have he' := (abs_le.1 he).2
    have hq : (a * (1 + a ^ 2 / 4)) ^ 2 / 2 = a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 + a ^ 6 / 32 := by
      ring
    have h6 : 0 ≤ a ^ 6 := by positivity
    have hkey : exp (a ^ 2 / 2) ≤ cosh (a * (1 + a ^ 2 / 4)) := by linarith
    have h := mul_le_mul_of_nonneg_right hkey (exp_pos (-(a ^ 2 / 2))).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    linarith

theorem mixtureDistance_zero_eq {a : ℝ} (ha : 0 < a) :
    mixtureDistance a 0 = 2 * normalCDF (positiveRoot a 0) - normalCDF (positiveRoot a 0 - a) -
      normalCDF (positiveRoot a 0 + a) := by
  have hh : |(0 : ℝ)| < a := by rwa [abs_zero]
  rw [mixtureDistance_eq_cdfDifference_roots ha hh, negativeRoot, neg_zero, cdfDifference_neg,
    neg_zero]
  unfold cdfDifference
  rw [show positiveRoot a 0 - (0 + a) = positiveRoot a 0 - a by ring,
    show positiveRoot a 0 - (0 - a) = positiveRoot a 0 + a by ring]
  ring

theorem tendsto_mixtureDistance_zero_div_sq :
    Tendsto (fun a ↦ mixtureDistance a 0 / a ^ 2) (𝓝[>] 0) (𝓝 (normalPDF 1)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun x ↦ x * normalPDF x) 1 :=
    (continuous_id.mul continuous_normalPDF).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
  refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), ?_⟩
  intro a ha hd
  have ha0 : 0 < a := ha
  rw [Real.dist_eq, sub_zero, abs_of_pos ha0, lt_min_iff] at hd
  obtain ⟨hs1, hs2⟩ := positiveRoot_zero_bounds ha0 hd.1.le
  obtain ⟨ζ, hζ, hζeq⟩ := exists_second_difference_eq ha0 (positiveRoot a 0)
  show dist (mixtureDistance a 0 / a ^ 2) (normalPDF 1) < ε
  rw [mixtureDistance_zero_eq ha0, hζeq, mul_div_cancel_left₀ _ (pow_pos ha0 2).ne']
  have h1 : dist ζ 1 < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [hζ.1, hζ.2, hd.1, hd.2]
  have := hball h1
  simpa using this

theorem minimalMixtureDistance_eq_zero_shift {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    minimalMixtureDistance a = mixtureDistance a 0 := by
  obtain ⟨z, ⟨hz, hzeq⟩, -⟩ := thm_classification.2.2.2.1
  obtain ⟨l1, -, -, -, hsmall, -⟩ := thm_classification.2.2.2.2 z hz hzeq
  obtain ⟨h, hh, hmin⟩ := exists_mixtureDistance_eq_min ha
  have h0 : h = 0 := (hsmall a ha (by linarith) h hh).1 hmin
  rw [← hmin, h0]

theorem tendsto_minimalMixtureDistance_div_sq :
    Tendsto (fun a ↦ minimalMixtureDistance a / a ^ 2) (𝓝[>] 0) (𝓝 (normalPDF 1)) := by
  refine tendsto_mixtureDistance_zero_div_sq.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
  rw [minimalMixtureDistance_eq_zero_shift ha.1 ha.2.le]

theorem cosh_sinh_lower_root_fine :
    (2.24499697329536 : ℝ) ≤ cosh 1.4480888715 ∧ cosh (1.4480888715 : ℝ) ≤ 2.24499697329598 ∧
      sinh (1.4480888715 : ℝ) ≤ 2.00997796259262 := by
  obtain ⟨c1, c2, -, s2⟩ := cosh_sinh_bounds_of_taylor (z := 1.4480888715)
    (l := 2.06275905909716) (u := 2.06275905909744) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨le_trans (by norm_num) c1, c2.trans (by norm_num), s2.trans (by norm_num)⟩

theorem cosh_sinh_upper_root_fine :
    (2.24499697631033 : ℝ) ≤ cosh 1.448088873 ∧ cosh (1.448088873 : ℝ) ≤ 2.24499697631095 ∧
      (2.00997796595949 : ℝ) ≤ sinh 1.448088873 := by
  obtain ⟨c1, c2, s1, -⟩ := cosh_sinh_bounds_of_taylor (z := 1.448088873)
    (l := 2.06275906064423) (u := 2.06275906064451) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨le_trans (by norm_num) c1, c2.trans (by norm_num), le_trans (by norm_num) s1⟩

theorem logCosh_sub_lower_neg_fine :
    2 * log (cosh 1.4480888715) - 1.4480888715 * cosh 1.4480888715 / sinh 1.4480888715 < 0 := by
  obtain ⟨hc1, hc2, hs2⟩ := cosh_sinh_lower_root_fine
  have hs : 0 < sinh (1.4480888715 : ℝ) := sinh_pos_iff.2 (by norm_num)
  have hw : (1.61740834679 : ℝ) ≤ 1.4480888715 * cosh 1.4480888715 / sinh 1.4480888715 := by
    rw [le_div_iff₀ hs]
    linarith
  have he : (2.24499697419154 : ℝ) ≤ exp (1.61740834679 / 2) :=
    le_exp_of_taylor (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : 2 * log (cosh 1.4480888715) < 1.61740834679 := by
    rw [show 2 * log (cosh 1.4480888715) = log (cosh 1.4480888715 ^ 2) by rw [log_pow]; norm_num,
      log_lt_iff_lt_exp (pow_pos (cosh_pos _) 2), exp_eq_sq_half]
    have h1 := pow_le_pow_left₀ (cosh_pos _).le hc2 2
    have h2 := pow_le_pow_left₀ (by norm_num) he 2
    have h3 : (2.24499697329598 : ℝ) ^ 2 < 2.24499697419154 ^ 2 := by norm_num
    linarith
  linarith

theorem logCosh_sub_upper_pos_fine :
    0 < 2 * log (cosh 1.448088873) - 1.448088873 * cosh 1.448088873 / sinh 1.448088873 := by
  obtain ⟨hc1, hc2, hs1⟩ := cosh_sinh_upper_root_fine
  have hs : 0 < sinh (1.448088873 : ℝ) := sinh_pos_iff.2 (by norm_num)
  have hw : 1.448088873 * cosh 1.448088873 / sinh 1.448088873 ≤ (1.61740834794 : ℝ) := by
    rw [div_le_iff₀ hs]
    linarith
  have he : exp (1.61740834794 / 2) ≤ (2.24499697548368 : ℝ) :=
    exp_le_of_taylor (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : 1.61740834794 < 2 * log (cosh 1.448088873) := by
    rw [show 2 * log (cosh 1.448088873) = log (cosh 1.448088873 ^ 2) by rw [log_pow]; norm_num,
      lt_log_iff_exp_lt (pow_pos (cosh_pos _) 2), exp_eq_sq_half]
    have h1 := pow_le_pow_left₀ (by norm_num) hc1 2
    have h2 := pow_le_pow_left₀ (exp_pos _).le he 2
    have h3 : (2.24499697548368 : ℝ) ^ 2 < 2.24499697631033 ^ 2 := by norm_num
    linarith
  linarith

theorem logCosh_root_mem_fine {z : ℝ} (hz : 0 < z) (h : 2 * log (cosh z) = z / tanh z) :
    1.4480888715 < z ∧ z < 1.448088873 := by
  rw [div_tanh_eq] at h
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩
  · have := strictMonoOn_logCosh_sub.monotoneOn (mem_Ioi.2 hz) (mem_Ioi.2 (by norm_num)) hle
    linarith [logCosh_sub_lower_neg_fine]
  · have := strictMonoOn_logCosh_sub.monotoneOn (mem_Ioi.2 (by norm_num)) (mem_Ioi.2 hz) hle
    linarith [logCosh_sub_upper_pos_fine]

theorem sqrt_logCosh_root_bounds_fine {z : ℝ} (hz : 0 < z)
    (h : 2 * log (cosh z) = z / tanh z) :
    (1.27177370 : ℝ) < √(2 * log (cosh z)) ∧ √(2 * log (cosh z)) < 1.27177371 := by
  obtain ⟨h1, h2⟩ := logCosh_root_mem_fine hz h
  have hc1 : cosh (1.4480888715 : ℝ) < cosh z := cosh_lt_cosh.2 (by
    rw [abs_of_pos (by norm_num), abs_of_pos hz]
    exact h1)
  have hc2 : cosh z < cosh (1.448088873 : ℝ) := cosh_lt_cosh.2 (by
    rw [abs_of_pos hz, abs_of_pos (by norm_num : (0 : ℝ) < 1.448088873)]
    exact h2)
  obtain ⟨l1, -, -⟩ := cosh_sinh_lower_root_fine
  obtain ⟨-, u2, -⟩ := cosh_sinh_upper_root_fine
  have e1 : exp ((1.27177370 : ℝ) ^ 2 / 2) ≤ 2.24499697107416 :=
    exp_le_of_taylor (by positivity) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e2 : (2.24499699962417 : ℝ) ≤ exp ((1.27177371 : ℝ) ^ 2 / 2) :=
    le_exp_of_taylor (by positivity) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  constructor
  · rw [lt_sqrt (by norm_num)]
    have : (1.27177370 : ℝ) ^ 2 / 2 < log (cosh z) := by
      rw [lt_log_iff_exp_lt (cosh_pos z)]
      linarith
    linarith
  · rw [sqrt_lt' (by norm_num)]
    have : log (cosh z) < (1.27177371 : ℝ) ^ 2 / 2 := by
      rw [log_lt_iff_lt_exp (cosh_pos z)]
      linarith
    linarith

theorem normalCDF_lower_bound_fine : (0.89827323 : ℝ) < normalCDF 1.27177370 := by
  rw [normalCDF_eq_integral_exp]
  have hI := (abs_sub_le_iff.1 (integral_exp_neg_sq_bounds (x := 1.27177370) (by norm_num)
    (by norm_num))).2
  generalize (∫ t in (0 : ℝ)..1.27177370, exp (-t ^ 2 / 2)) = I at hI ⊢
  have hlo : (0.998322944371708 : ℝ) ≤ I := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hI
    linarith
  obtain ⟨r1, r2⟩ := sqrt_two_pi_bounds
  have hr : 0 < √(2 * π) := by linarith
  have h3 : (0.998322944371708 : ℝ) / 2.506628274631001 ≤ (√(2 * π))⁻¹ * I := by
    rw [inv_mul_eq_div, div_le_div_iff₀ (by norm_num) hr]
    nlinarith
  have h4 : (0.89827323 : ℝ) < 1 / 2 + 0.998322944371708 / 2.506628274631001 := by norm_num
  linarith

theorem normalCDF_upper_bound_fine : normalCDF 1.27177371 < (0.89827324 : ℝ) := by
  rw [normalCDF_eq_integral_exp]
  have hI := (abs_sub_le_iff.1 (integral_exp_neg_sq_bounds (x := 1.27177371) (by norm_num)
    (by norm_num))).1
  generalize (∫ t in (0 : ℝ)..1.27177371, exp (-t ^ 2 / 2)) = I at hI ⊢
  have hhi : I ≤ (0.998322948827658 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hI
    linarith
  obtain ⟨r1, r2⟩ := sqrt_two_pi_bounds
  have hr : 0 < √(2 * π) := by linarith
  have h3 : (√(2 * π))⁻¹ * I ≤ (0.998322948827658 : ℝ) / 2.506628274631000 := by
    rw [inv_mul_eq_div, div_le_div_iff₀ hr (by norm_num)]
    nlinarith
  have h4 : 1 / 2 + (0.998322948827658 : ℝ) / 2.506628274631000 < 0.89827324 := by norm_num
  linarith

theorem logCosh_root_numerics_fine {z : ℝ} (hz : 0 < z) (h : 2 * log (cosh z) = z / tanh z) :
    (1.27177370 : ℝ) < √(2 * log (cosh z)) ∧ √(2 * log (cosh z)) < 1.27177371 ∧
      (0.89827323 : ℝ) < cdf (gaussianReal 0 1) √(2 * log (cosh z)) ∧
      cdf (gaussianReal 0 1) √(2 * log (cosh z)) < 0.89827324 := by
  obtain ⟨h1, h2⟩ := sqrt_logCosh_root_bounds_fine hz h
  rw [cdf_gaussianReal_zero_one]
  exact ⟨h1, h2, normalCDF_lower_bound_fine.trans (strictMono_normalCDF h1),
    (strictMono_normalCDF h2).trans normalCDF_upper_bound_fine⟩

end P0047
