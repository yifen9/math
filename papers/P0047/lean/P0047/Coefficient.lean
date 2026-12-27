module

public import P0047.Detection

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped Topology ENNReal RealInnerProductSpace

theorem tendsto_varianceCondExp_div_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V G : Ω → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    (hG : Measurable G) (hV1 : ∀ ω, ‖V ω‖ ≤ 1)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G V P) :
    Tendsto (fun t : ℝ ↦ varianceCondExp P V (fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω) / t ^ 2)
      (𝓝[>] 0) (𝓝 (covarianceHSNorm P V ^ 2)) := by
  have hc1 : ‖∫ x, V x ∂P‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 1) (ae_of_all _ hV1)
    rwa [probReal_univ, mul_one] at this
  have hW : Measurable fun ω ↦ V ω - ∫ x, V x ∂P := hV.sub_const _
  have hb : ∀ ω, ‖V ω - ∫ x, V x ∂P‖ ≤ 2 := fun ω ↦
    (norm_sub_le _ _).trans (by linarith [hV1 ω])
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable 1 (ae_of_all _ hV1)
  have h0 : ∫ ω, (V ω - ∫ x, V x ∂P) ∂P = 0 := by
    rw [integral_sub hVi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hσ2 : covarianceHSNorm P V ^ 2 =
      ∫ ω, ∫ ω', ⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫ ^ 2 ∂P ∂P := by
    rw [covarianceHSNorm, Real.sq_sqrt (integral_nonneg fun ω ↦
      integral_nonneg fun ω' ↦ sq_nonneg _)]
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
    tendsto_integral_sq_div (P := P) hW hb h0 (e := EuclideanSpace.basisFun (Fin d) ℝ j)
      (le_of_eq ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j))
  rw [sum_integral_sq_eq hW hb, ← hσ2] at hsum
  refine Tendsto.congr (fun t ↦ ?_) hsum
  rw [varianceCondExp_shift_eq hV hV1 hG hGlaw hind t, Finset.sum_div]

theorem one_div_normalPDF_one : 1 / normalPDF 1 = √(2 * π * exp 1) := by
  have h1 : normalPDF 1 = (√(2 * π))⁻¹ * (exp (1 / 2))⁻¹ := by
    rw [normalPDF, ← exp_neg]
    norm_num
  rw [h1, Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity), ← exp_half, one_div, mul_inv,
    inv_inv, inv_inv]

theorem tendsto_recovery_div_totalVariation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Fin 2} {G : Ω → EuclideanSpace ℝ (Fin 1)}
    (hB : Measurable B) (hG : Measurable G) (h0 : P (B ⁻¹' {0}) = 2⁻¹)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1))) (hind : IndepFun G B P) :
    Tendsto (fun t : ℝ ↦
      varianceCondExp P
        (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (if B ω = 0 then (1 : ℝ) else -1))
        (fun ω ↦ t • EuclideanSpace.single (0 : Fin 1) (if B ω = 0 then (1 : ℝ) else -1) + G ω) /
      totalVariation
        (P.map fun ω ↦
          t • EuclideanSpace.single (0 : Fin 1) (if B ω = 0 then (1 : ℝ) else -1) + G ω)
        (stdGaussian (EuclideanSpace ℝ (Fin 1)))) (𝓝[>] 0) (𝓝 (√(2 * π * exp 1))) := by
  set v : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ EuclideanSpace.single (0 : Fin 1) (if i = 0 then (1 : ℝ) else -1) with hv
  set V : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ v (B ω) with hVdef
  have hVm : Measurable V := (Measurable.of_discrete (f := v)).comp hB
  have hV1 : ∀ ω, ‖V ω‖ ≤ 1 := fun ω ↦ by
    simp only [hVdef, hv, PiLp.norm_single]
    split_ifs <;> norm_num
  have hindV : IndepFun G V P := hind.comp measurable_id (Measurable.of_discrete (f := v))
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have h1 : P (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, prob_compl_eq_one_sub hs0, h0, ENNReal.one_sub_inv_two]
  have hr0 : P.real (B ⁻¹' {0}) = 2⁻¹ := by rw [measureReal_def, h0]; norm_num
  have hr1 : P.real (B ⁻¹' {1}) = 2⁻¹ := by rw [measureReal_def, h1]; norm_num
  have hmean : ∫ x, V x ∂P = 0 := by
    simp only [hVdef]
    rw [integral_comp_label hB v, Fin.sum_univ_two, hr0, hr1]
    ext i
    fin_cases i
    norm_num [hv, PiLp.single_apply]
  have hC1 : covarianceHSNorm P V = 1 := by
    unfold covarianceHSNorm
    rw [hmean]
    have hpt : ∀ ω ω', ⟪V ω - 0, V ω' - 0⟫ ^ 2 = 1 := by
      intro ω ω'
      simp only [sub_zero, hVdef, hv]
      split_ifs <;> simp [EuclideanSpace.inner_single_left]
    simp_rw [hpt]
    simp
  have hR := tendsto_varianceCondExp_div_sq hVm hG hV1 hGlaw hindV
  simp only [hmean, sub_zero] at hR
  rw [hC1, one_pow] at hR
  have hTVeq : ∀ t : ℝ, 0 < t →
      totalVariation (P.map fun ω ↦ t • V ω + G ω) (stdGaussian (EuclideanSpace ℝ (Fin 1))) =
        mixtureDistance t 0 := by
    intro t ht
    have hexp := explicit_model t 0 hB hG h0 hGlaw hind ht
    simp only at hexp
    obtain ⟨-, hT⟩ := hexp
    have hY : (fun ω ↦ t • V ω + G ω) =
        fun ω ↦ EuclideanSpace.single (0 : Fin 1) (if B ω = 0 then 0 + t else 0 - t) + G ω := by
      funext ω
      simp only [hVdef, hv]
      congr 1
      ext i
      fin_cases i
      split_ifs <;> simp
    rw [hY, hT]
  have hTV : Tendsto (fun t : ℝ ↦ totalVariation (P.map fun ω ↦ t • V ω + G ω)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) / t ^ 2) (𝓝[>] 0) (𝓝 (normalPDF 1)) := by
    refine tendsto_mixtureDistance_zero_div_sq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hTVeq t ht]
  have hdiv := hR.div hTV (normalPDF_pos 1).ne'
  rw [one_div_normalPDF_one] at hdiv
  show Tendsto (fun t : ℝ ↦ varianceCondExp P V (fun ω ↦ t • V ω + G ω) /
    totalVariation (P.map fun ω ↦ t • V ω + G ω) (stdGaussian (EuclideanSpace ℝ (Fin 1))))
    (𝓝[>] 0) (𝓝 (√(2 * π * exp 1)))
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 (ne_of_gt ht))]

end P0047
