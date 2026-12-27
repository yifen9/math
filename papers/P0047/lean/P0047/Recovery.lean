module

public import P0047.Theorems
public import P0047.Testing

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped Topology

theorem cor_recovery_tendsto {ι : Type*} (l : Filter ι) (d : ι → ℕ) (H : ι → Type)
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)] [∀ k, CompleteSpace (H k)]
    [∀ k, MeasurableSpace (H k)] [∀ k, BorelSpace (H k)] (Ω : ι → Type)
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (X G : ∀ k, Ω k → EuclideanSpace ℝ (Fin (d k))) (V : ∀ k, Ω k → H k)
    (hX : ∀ k, Measurable (X k)) (hG : ∀ k, Measurable (G k))
    (hV : ∀ k, StronglyMeasurable (V k)) (hV1 : ∀ k ω, ‖V k ω‖ ≤ 1)
    (hGlaw : ∀ k, (P k).map (G k) = stdGaussian (EuclideanSpace ℝ (Fin (d k))))
    (hind : ∀ k, IndepFun (G k) (fun ω ↦ (X k ω, V k ω)) (P k)) :
    (Tendsto (fun k ↦ totalVariation ((P k).map (X k + G k))
        (stdGaussian (EuclideanSpace ℝ (Fin (d k))))) l (𝓝 0) →
      Tendsto (fun k ↦ varianceCondExp (P k) (V k) (X k + G k)) l (𝓝 0)) ∧
    ∀ c : ℝ, (∀ᶠ k in l, c ≤ varianceCondExp (P k) (V k) (X k + G k)) →
      ∀ᶠ k in l, c / (2 ^ 42 * π) ≤ totalVariation ((P k).map (X k + G k))
        (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := by
  have hR : ∀ k, varianceCondExp (P k) (V k) (X k + G k) ≤ 2 ^ 42 * π *
      totalVariation ((P k).map (X k + G k)) (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) :=
    fun k ↦ thm_total_variation (d k) (H k) (Ω k) (P k) (X k) (G k) (V k) (hX k) (hG k) (hV k)
      (hV1 k) (hGlaw k) (hind k)
  constructor
  · intro hT
    refine squeeze_zero (fun k ↦ varianceCondExp_nonneg (P := P k) (V k) (X k + G k)) hR ?_
    simpa using hT.const_mul (2 ^ 42 * π)
  · intro c hc
    filter_upwards [hc] with k hk
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 42 * π)]
    linarith [hR k]

section

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X G : Ω → EuclideanSpace ℝ (Fin d)} {V : Ω → H}

omit [MeasurableSpace H] [BorelSpace H] in
theorem condExp_ae_eq_of_varianceCondExp_le_zero (hX : Measurable X) (hG : Measurable G)
    (hV1 : ∀ ω, ‖V ω‖ ≤ 1)
    (h : varianceCondExp P V (X + G) ≤ 0) :
    P[V | MeasurableSpace.comap (X + G) inferInstance] =ᵐ[P] fun _ ↦ ∫ x, V x ∂P := by
  set Z := P[V | MeasurableSpace.comap (X + G) inferInstance] with hZ
  set c := ∫ x, V x ∂P with hc
  have hm : MeasurableSpace.comap (X + G) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    (hX.add hG).comap_le
  have hZm : StronglyMeasurable Z := stronglyMeasurable_condExp.mono hm
  have hZ1 : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ hV1)
  have hc1 : ‖c‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 1) (ae_of_all _ hV1)
    rwa [probReal_univ, mul_one] at this
  have hint : Integrable (fun ω ↦ ‖Z ω - c‖ ^ 2) P := by
    refine Integrable.of_bound
      ((hZm.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2) 4 ?_
    filter_upwards [hZ1] with ω hω
    have h1 : ‖Z ω - c‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (Z ω - c)]
  have h0 : ∫ ω, ‖Z ω - c‖ ^ 2 ∂P = 0 :=
    le_antisymm h (varianceCondExp_nonneg (P := P) V (X + G))
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hint).1 h0
  filter_upwards [hae] with ω hω
  simpa [sub_eq_zero] using hω

theorem cor_recovery_zero (hX : Measurable X) (hG : Measurable G) (hV : StronglyMeasurable V)
    (hV1 : ∀ ω, ‖V ω‖ ≤ 1) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (X ω, V ω)) P)
    (h0 : totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 ∨
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) = 0 ∨
      klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) = 0) :
    P[V | MeasurableSpace.comap (X + G) inferInstance] =ᵐ[P] fun _ ↦ ∫ x, V x ∂P := by
  refine condExp_ae_eq_of_varianceCondExp_le_zero hX hG hV1 ?_
  rcases h0 with hT | hJ
  · have h := thm_total_variation d H Ω P X G V hX hG hV hV1 hGlaw hind
    rw [hT, mul_zero] at h
    exact h
  · obtain ⟨δ, hδ, hb⟩ := thm_sharp.1 1 one_pos
    have h := hb d H Ω P X G V hX hG hV hV1 hGlaw hind 0 le_rfl hδ.le
      (by rw [ENNReal.ofReal_zero]; exact hJ)
    simpa using h

theorem cor_testing (hX : Measurable X) (hG : Measurable G) (hV : StronglyMeasurable V)
    (hV1 : ∀ ω, ‖V ω‖ ≤ 1) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (X ω, V ω)) P) :
    IsLeast {e | ∃ A, MeasurableSet A ∧
        e = (stdGaussian (EuclideanSpace ℝ (Fin d))).real A + (P.map (X + G)).real Aᶜ}
      (1 - totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
    1 - totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      1 - varianceCondExp P V (X + G) / (2 ^ 42 * π) := by
  refine ⟨isLeast_error_sum _ _, ?_⟩
  have h := thm_total_variation d H Ω P X G V hX hG hV hV1 hGlaw hind
  have h' : varianceCondExp P V (X + G) / (2 ^ 42 * π) ≤
      totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 42 * π)]
    linarith
  linarith

end

end P0047
