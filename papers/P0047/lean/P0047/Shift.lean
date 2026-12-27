module

public import P0047.Classification
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped Topology ENNReal

section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem sq_integral_mul_le {f W : Ω → ℝ} (hfi : Integrable (fun ω ↦ f ω ^ 2) P)
    (hWf : Integrable (fun ω ↦ W ω * f ω) P) (hW : ∀ ω, |W ω| ≤ 1) :
    (∫ ω, W ω * f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set e := ∫ ω, W ω * f ω ∂P
  have hle : ∫ ω, (2 * e * (W ω * f ω) - e ^ 2) ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
    refine integral_mono ((hWf.const_mul (2 * e)).sub (integrable_const _)) hfi fun ω ↦ ?_
    have h1 : W ω ^ 2 ≤ 1 := by
      have := abs_le.1 (hW ω)
      nlinarith
    nlinarith [sq_nonneg (f ω - e * W ω), mul_nonneg (sq_nonneg e) (sub_nonneg.2 h1)]
  rw [integral_sub (hWf.const_mul (2 * e)) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hle
  nlinarith [hle]

theorem varianceCondExp_bounds {V : Ω → ℝ} {Y : Ω → E} {W : Ω → ℝ} (hY : Measurable Y)
    (hV : Measurable V) (hV1 : ∀ ω, |V ω| ≤ 1) (hmean : ∫ ω, V ω ∂P = 0)
    (hW : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] W) (hW1 : ∀ ω, |W ω| ≤ 1) :
    (∫ ω, W ω * V ω ∂P) ^ 2 ≤ varianceCondExp P V Y ∧ varianceCondExp P V Y ≤ 1 := by
  have hm : MeasurableSpace.comap Y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hY.comap_le
  have hWm : Measurable W := hW.measurable.mono hm le_rfl
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hV1 ω)
  have hWVi : Integrable (W * V) P := Integrable.of_bound (hWm.mul hV).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (W ω), abs_nonneg (V ω), hW1 ω, hV1 ω])
  set f := P[V | MeasurableSpace.comap Y inferInstance] with hf
  have hfm : StronglyMeasurable f := stronglyMeasurable_condExp.mono hm
  have hf1 : ∀ᵐ ω ∂P, |f ω| ≤ 1 := by
    have := ae_bdd_norm_condExp_of_ae_bdd_norm (μ := P) (m := MeasurableSpace.comap Y inferInstance)
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs (V ω)).trans_le (hV1 ω))
    simpa [Real.norm_eq_abs, hf] using this
  have hR : varianceCondExp P V Y = ∫ ω, f ω ^ 2 ∂P := by
    unfold varianceCondExp
    rw [hmean]
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, hf]
  have hfsq : Integrable (fun ω ↦ f ω ^ 2) P := Integrable.of_bound
    (hfm.aestronglyMeasurable.pow 2) 1 (by
      filter_upwards [hf1] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hω)
  have hWf : Integrable (fun ω ↦ W ω * f ω) P := Integrable.of_bound
    (hWm.aestronglyMeasurable.mul hfm.aestronglyMeasurable) 1 (by
      filter_upwards [hf1] with ω hω
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (W ω), abs_nonneg (f ω), hW1 ω])
  have hce : P[W * V | MeasurableSpace.comap Y inferInstance] =ᵐ[P] W * f :=
    condExp_mul_of_stronglyMeasurable_left hW hWVi hVi
  have he : ∫ ω, W ω * V ω ∂P = ∫ ω, W ω * f ω ∂P :=
    (integral_condExp (f := W * V) hm).symm.trans (integral_congr_ae hce)
  constructor
  · rw [he, hR]
    exact sq_integral_mul_le hfsq hWf hW1
  · rw [hR]
    calc ∫ ω, f ω ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono_ae hfsq (integrable_const 1) (by
          filter_upwards [hf1] with ω hω
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) hω)
      _ = 1 := by simp

end

section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : Ω → Fin 2} {Y : Ω → E} {A : Set E}

theorem measurableSet_success (hB : Measurable B) (hY : Measurable Y) (hA : MeasurableSet A) :
    MeasurableSet {ω | (Y ω ∈ A ↔ B ω = 0)} := by
  have e : {ω | (Y ω ∈ A ↔ B ω = 0)} =
      (B ⁻¹' {0} ∩ Y ⁻¹' A) ∪ ((B ⁻¹' {0})ᶜ ∩ (Y ⁻¹' A)ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff,
      mem_compl_iff]
    tauto
  rw [e]
  exact ((hB (measurableSet_singleton 0)).inter (hY hA)).union
    ((hB (measurableSet_singleton 0)).compl.inter (hY hA).compl)

theorem integral_sign_mul [DecidablePred (· ∈ A)] (hB : Measurable B) (hY : Measurable Y)
    (hA : MeasurableSet A) :
    ∫ ω, (if Y ω ∈ A then (1 : ℝ) else -1) * (if B ω = 0 then (1 : ℝ) else -1) ∂P =
      2 * P.real {ω | (Y ω ∈ A ↔ B ω = 0)} - 1 := by
  set S := {ω | (Y ω ∈ A ↔ B ω = 0)} with hSdef
  have hS : MeasurableSet S := measurableSet_success hB hY hA
  have hpt : ∀ ω, (if Y ω ∈ A then (1 : ℝ) else -1) * (if B ω = 0 then (1 : ℝ) else -1) =
      2 * S.indicator 1 ω - 1 := by
    intro ω
    by_cases h1 : B ω = 0 <;> by_cases h2 : Y ω ∈ A <;>
      simp [hSdef, h1, h2, Set.indicator] <;> norm_num
  simp_rw [hpt]
  have hSi : Integrable (S.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hS
  rw [integral_sub (hSi.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_one hS, integral_const, probReal_univ, one_smul]

end

theorem cor_large_shift :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Ω → Fin 2) (G : Ω → EuclideanSpace ℝ (Fin 1)), Measurable B ∧ Measurable G ∧
      P (B ⁻¹' {0}) = 2⁻¹ ∧ P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) ∧
      IndepFun G B P) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → Fin 2)
      (G : Ω → EuclideanSpace ℝ (Fin 1)), Measurable B → Measurable G → P (B ⁻¹' {0}) = 2⁻¹ →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) → IndepFun G B P →
      (∀ a : ℝ, 0 < a → totalVariation (P.map fun ω ↦
        EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) < 1 / 2) ∧
      Tendsto (fun a : ℝ ↦ varianceCondExp P (fun ω ↦ if B ω = 0 then (1 : ℝ) else -1)
        (fun ω ↦ EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω)) atTop (𝓝 1) ∧
      Tendsto (fun a : ℝ ↦ totalVariation (P.map fun ω ↦
        EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω)
        (stdGaussian (EuclideanSpace ℝ (Fin 1)))) atTop (𝓝 (1 / 2)) := by
  refine ⟨thm_classification.2.1, ?_⟩
  intro Ω _ P _ B G hB hG h0 hGl hind
  have hmodel : ∀ a : ℝ, 0 < a →
      totalVariation ((cond P (B ⁻¹' {0})).map fun ω ↦
          EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω)
        ((cond P (B ⁻¹' {1})).map fun ω ↦
          EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω) =
        2 * normalCDF (a / 2) - 1 ∧
      totalVariation (P.map fun ω ↦ EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) = normalCDF (a / 2) - 1 / 2 := by
    intro a ha
    have hY : (fun ω ↦ EuclideanSpace.single (0 : Fin 1)
        (if B ω = 0 then a / 2 + a / 2 else a / 2 - a / 2) + G ω) =
        fun ω ↦ EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω := by
      funext ω
      by_cases hb : B ω = 0 <;> simp [hb]
    have h := thm_classification.2.2.1 (a / 2) (a / 2) Ω P B G hB hG h0 hGl hind (half_pos ha)
    simp only at h
    rw [hY, cdf_gaussianReal_zero_one, mixtureDistance_self (half_pos ha)] at h
    exact h
  have hΦ : Tendsto (fun a : ℝ ↦ normalCDF (a / 2)) atTop (𝓝 1) :=
    tendsto_normalCDF_atTop.comp (tendsto_id.atTop_div_const two_pos)
  have hV : Measurable fun ω ↦ if B ω = 0 then (1 : ℝ) else -1 :=
    (Measurable.of_discrete (f := fun b : Fin 2 ↦ if b = 0 then (1 : ℝ) else -1)).comp hB
  have hV1 : ∀ ω, |(if B ω = 0 then (1 : ℝ) else -1)| ≤ 1 := fun ω ↦ by
    split_ifs <;> norm_num
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have hr0 : P.real (B ⁻¹' {0}) = 2⁻¹ := by
    rw [measureReal_def, h0, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hr1 : P.real (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, probReal_compl_eq_one_sub hs0, hr0]
    norm_num
  have hmean : ∫ ω, (if B ω = 0 then (1 : ℝ) else -1) ∂P = 0 := by
    rw [integral_comp_label hB (fun b : Fin 2 ↦ if b = 0 then (1 : ℝ) else -1), Fin.sum_univ_two,
      hr0, hr1]
    norm_num
  have hb : ∀ a : ℝ, 0 < a → (2 * normalCDF (a / 2) - 1) ^ 2 ≤
      varianceCondExp P (fun ω ↦ if B ω = 0 then (1 : ℝ) else -1)
        (fun ω ↦ EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω) ∧
      varianceCondExp P (fun ω ↦ if B ω = 0 then (1 : ℝ) else -1)
        (fun ω ↦ EuclideanSpace.single 0 (if B ω = 0 then a else 0) + G ω) ≤ 1 := by
    intro a ha
    have hX : Measurable fun ω ↦ EuclideanSpace.single (0 : Fin 1) (if B ω = 0 then a else 0) :=
      (Measurable.of_discrete (f := fun b : Fin 2 ↦
        EuclideanSpace.single (0 : Fin 1) (if b = 0 then a else 0))).comp hB
    have hYm : Measurable fun ω ↦ EuclideanSpace.single (0 : Fin 1)
        (if B ω = 0 then a else 0) + G ω := hX.add hG
    classical
    obtain ⟨⟨A, hA, hAeq⟩, -⟩ := cor_bayes hB hYm h0
    rw [(hmodel a ha).1] at hAeq
    have hw : Measurable fun y : EuclideanSpace ℝ (Fin 1) ↦ if y ∈ A then (1 : ℝ) else -1 :=
      Measurable.ite hA measurable_const measurable_const
    have hW : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ EuclideanSpace.single (0 : Fin 1)
        (if B ω = 0 then a else 0) + G ω) inferInstance]
        (fun ω ↦ if EuclideanSpace.single (0 : Fin 1) (if B ω = 0 then a else 0) + G ω ∈ A
          then (1 : ℝ) else -1) :=
      (hw.comp (comap_measurable _)).stronglyMeasurable
    have hW1 : ∀ ω, |(if EuclideanSpace.single (0 : Fin 1) (if B ω = 0 then a else 0) + G ω ∈ A
        then (1 : ℝ) else -1)| ≤ 1 := fun ω ↦ by
      split_ifs <;> norm_num
    obtain ⟨hlo, hhi⟩ := varianceCondExp_bounds hYm hV hV1 hmean hW hW1
    rw [integral_sign_mul hB hYm hA, ← hAeq] at hlo
    refine ⟨le_of_eq_of_le ?_ hlo, hhi⟩
    ring
  refine ⟨fun a ha ↦ ?_, ?_, ?_⟩
  · rw [(hmodel a ha).2]
    linarith [normalCDF_lt_one (a / 2)]
  · have hlow := ((hΦ.const_mul 2).sub_const 1).pow 2
    rw [show ((2 : ℝ) * 1 - 1) ^ 2 = 1 by norm_num] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (by filter_upwards [eventually_gt_atTop 0] with a ha; exact (hb a ha).1)
      (by filter_upwards [eventually_gt_atTop 0] with a ha; exact (hb a ha).2)
  · have h2 := hΦ.sub_const (1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    exact ((hmodel a ha).2).symm

end P0047
