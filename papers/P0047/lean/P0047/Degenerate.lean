module

public import P0047.Theorems
public import P0047.Classification

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped ENNReal

theorem information_lower_of_one_le {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) (B : Ω → α) (Y : Ω → β) {n : ℕ} {η ε : ℝ}
    (hη : 1 ≤ η) :
    ENNReal.ofReal ((1 - η) * √(((n : ℝ) - 1) * ε)) ≤ mutualInformation P B Y := by
  rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (Real.sqrt_nonneg _))]
  exact zero_le

theorem not_exists_ofReal_eq_of_klDiv_eq_top {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (h1 : klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map Y) = ∞)
    (h2 : klDiv (P.map Y) (stdGaussian (EuclideanSpace ℝ (Fin d))) = ∞) :
    ¬ ∃ J : ℝ, 0 ≤ J ∧
      (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map Y) = ENNReal.ofReal J ∨
        klDiv (P.map Y) (stdGaussian (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal J) := by
  rintro ⟨J, -, h⟩
  rw [h1, h2, or_self] at h
  exact ENNReal.ofReal_ne_top h.symm

theorem affine_of_klDiv_eq_top {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X G : Ω → EuclideanSpace ℝ (Fin d)) (V : Ω → H)
    (h1 : klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) = ∞)
    (h2 : klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) = ∞)
    (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] H) :
    ∀ J : ℝ, 0 ≤ J →
      (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) = ENNReal.ofReal J ∨
        klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal J) →
      ∫ ω, ‖radialRetraction (L ((X + G) ω)) -
        P[V | MeasurableSpace.comap (X + G) inferInstance] ω‖ ^ 2 ∂P ≤ 11292 * J := by
  intro J hJ h
  exact absurd ⟨J, hJ, h⟩ (not_exists_ofReal_eq_of_klDiv_eq_top P (X + G) h1 h2)

theorem subsingleton_dim_zero : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  ⟨fun x y ↦ by
    ext i
    exact i.elim0⟩

theorem eq_of_dim_zero (μ ν : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : μ = ν := by
  have := subsingleton_dim_zero
  ext s -
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [hs.eq_univ, measure_univ, measure_univ]

theorem totalVariation_dim_zero (μ ν : Measure (EuclideanSpace ℝ (Fin 0)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : totalVariation μ ν = 0 := by
  rw [eq_of_dim_zero μ ν, totalVariation, tvDist_self, zero_div]

theorem totalVariation_cond_dim_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Fin 2} {Y : Ω → EuclideanSpace ℝ (Fin 0)}
    (hB : Measurable B) (h0 : P (B ⁻¹' {0}) = 2⁻¹) :
    totalVariation ((cond P (B ⁻¹' {0})).map Y) ((cond P (B ⁻¹' {1})).map Y) = 0 := by
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have h1 : P (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, prob_compl_eq_one_sub hs0, h0, ENNReal.one_sub_inv_two]
  have hn0 : P (B ⁻¹' {0}) ≠ 0 := by rw [h0]; simp
  have hn1 : P (B ⁻¹' {1}) ≠ 0 := by rw [h1]; simp
  have := cond_isProbabilityMeasure (μ := P) hn0
  have := cond_isProbabilityMeasure (μ := P) hn1
  exact totalVariation_dim_zero _ _

theorem not_classification_dim_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Fin 2} {Y : Ω → EuclideanSpace ℝ (Fin 0)}
    (hB : Measurable B) (h0 : P (B ⁻¹' {0}) = 2⁻¹) {a : ℝ} (ha : 0 < a) :
    totalVariation ((cond P (B ⁻¹' {0})).map Y) ((cond P (B ⁻¹' {1})).map Y) ≠
      2 * cdf (gaussianReal 0 1) a - 1 := by
  rw [totalVariation_cond_dim_zero (Y := Y) hB h0, cdf_gaussianReal_zero_one]
  have := strictMono_normalCDF ha
  rw [normalCDF_zero] at this
  intro h
  linarith

theorem covarianceHSNorm_dim_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Ω → EuclideanSpace ℝ (Fin 0)) : covarianceHSNorm P V = 0 := by
  have := subsingleton_dim_zero
  have hV : ∀ ω, V ω - ∫ x, V x ∂P = 0 := fun ω ↦ Subsingleton.elim _ _
  simp only [covarianceHSNorm, hV, inner_zero_left]
  simp

theorem condExp_dim_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → H) (Y : Ω → EuclideanSpace ℝ (Fin 0)) :
    P[V | MeasurableSpace.comap Y inferInstance] = fun _ ↦ ∫ x, V x ∂P := by
  have := subsingleton_dim_zero
  have hY : Y = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
  rw [hY, MeasurableSpace.comap_const, condExp_bot', probReal_univ, inv_one, one_smul]

theorem varianceCondExp_dim_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → H) (Y : Ω → EuclideanSpace ℝ (Fin 0)) : varianceCondExp P V Y = 0 := by
  unfold varianceCondExp
  rw [condExp_dim_zero P V Y]
  simp

theorem mutualInformation_dim_zero {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {B : Ω → α} (hB : Measurable B)
    (Y : Ω → EuclideanSpace ℝ (Fin 0)) : mutualInformation P B Y = 0 := by
  have := subsingleton_dim_zero
  have hY : Y = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
  have e1 : P.map (fun ω ↦ (B ω, Y ω)) =
      (P.map B).map (fun b ↦ (b, (0 : EuclideanSpace ℝ (Fin 0)))) := by
    rw [Measure.map_map (by fun_prop) hB]
    congr 1
    funext ω
    exact Prod.ext rfl (Subsingleton.elim _ _)
  have e2 : P.map Y = Measure.dirac 0 := by
    rw [hY, Measure.map_const, measure_univ, one_smul]
  unfold mutualInformation
  rw [e1, e2, Measure.prod_dirac]
  exact klDiv_self _

theorem affine_dim_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → H) (hV1 : ∀ ω, ‖V ω‖ ≤ 1) (Y : Ω → EuclideanSpace ℝ (Fin 0)) :
    ∃ L : EuclideanSpace ℝ (Fin 0) →ᵃ[ℝ] H,
      ∫ ω, ‖radialRetraction (L (Y ω)) -
        P[V | MeasurableSpace.comap Y inferInstance] ω‖ ^ 2 ∂P = 0 := by
  have hc1 : ‖∫ x, V x ∂P‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 1) (ae_of_all _ hV1)
    rwa [probReal_univ, mul_one] at this
  refine ⟨AffineMap.const ℝ (EuclideanSpace ℝ (Fin 0)) (∫ x, V x ∂P), ?_⟩
  rw [condExp_dim_zero P V Y]
  have hr : radialRetraction (∫ x, V x ∂P) = ∫ x, V x ∂P := by
    unfold radialRetraction
    simp [hc1]
  simp [hr]

theorem cor_minimal_detection_zero (d : ℕ) :
    IsLeast {τ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : Ω → Fin 2) (X G : Ω → EuclideanSpace ℝ (Fin d))
      (A : Set (EuclideanSpace ℝ (Fin d))), Measurable B ∧ Measurable X ∧ Measurable G ∧
      P (B ⁻¹' {0}) = 2⁻¹ ∧ P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      IndepFun G (fun ω ↦ (B ω, X ω)) P ∧ MeasurableSet A ∧
      1 / 2 ≤ P.real {ω | ((X + G) ω ∈ A ↔ B ω = 0)} ∧
      τ = totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))} 0 := by
  constructor
  · obtain ⟨Ω, _, P, _, B, G, hB, hG, hlaw, hGl, hind⟩ := exists_label_gaussian uniformFinTwo d
    have h0 : P (B ⁻¹' {0}) = 2⁻¹ := by
      rw [hlaw _ (measurableSet_singleton 0), uniformFinTwo_zero]
    have hind' : IndepFun G (fun ω ↦ (B ω, (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) ω)) P :=
      hind.comp measurable_id (by fun_prop : Measurable fun b : Fin 2 ↦
        (b, (0 : EuclideanSpace ℝ (Fin d))))
    have hXG : ((fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) + G) = G := by
      funext ω
      simp
    have hS : {ω | (((fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) + G :
        Ω → EuclideanSpace ℝ (Fin d)) ω ∈ univ ↔ B ω = 0)} =
        B ⁻¹' {0} := by
      ext ω
      simp
    refine ⟨Ω, inferInstance, P, inferInstance, B, fun _ ↦ 0, G, univ, hB, measurable_const, hG,
      h0, hGl, hind', MeasurableSet.univ, ?_, ?_⟩
    · rw [hS, measureReal_def, h0]
      norm_num
    · rw [hXG, hGl, totalVariation, tvDist_self, zero_div]
  · rintro τ ⟨Ω, _, P, _, B, X, G, A, -, -, -, -, -, -, -, -, rfl⟩
    exact div_nonneg tvDist_nonneg zero_le_two

end P0047
