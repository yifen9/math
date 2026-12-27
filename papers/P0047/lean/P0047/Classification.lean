module

public import P0047.Theorems
public import P0047.Testing

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped ENNReal

section

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : Ω → Fin 2} {Y : Ω → β}

omit [IsProbabilityMeasure P] in
theorem measureReal_inter_eq_half {s t : Set Ω} (hs : MeasurableSet s) (hPs : P s = 2⁻¹) :
    P.real (s ∩ t) = 2⁻¹ * (cond P s).real t := by
  rw [measureReal_def, measureReal_def, cond_apply hs, hPs, inv_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]
  ring

theorem success_eq (hB : Measurable B) (hY : Measurable Y) (h0 : P (B ⁻¹' {0}) = 2⁻¹)
    {A : Set β} (hA : MeasurableSet A) :
    P.real {ω | (Y ω ∈ A ↔ B ω = 0)} = 2⁻¹ + 2⁻¹ *
      (((cond P (B ⁻¹' {0})).map Y).real A - ((cond P (B ⁻¹' {1})).map Y).real A) := by
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have h1 : P (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, prob_compl_eq_one_sub hs0, h0, ENNReal.one_sub_inv_two]
  have hn1 : P (B ⁻¹' {1}) ≠ 0 := by rw [h1]; simp
  have := cond_isProbabilityMeasure (μ := P) hn1
  have hYA : MeasurableSet (Y ⁻¹' A) := hY hA
  have e : {ω | (Y ω ∈ A ↔ B ω = 0)} =
      (B ⁻¹' {0} ∩ Y ⁻¹' A) ∪ ((B ⁻¹' {0})ᶜ ∩ (Y ⁻¹' A)ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff,
      mem_compl_iff]
    tauto
  have hd : Disjoint (B ⁻¹' {0} ∩ Y ⁻¹' A) ((B ⁻¹' {0})ᶜ ∩ (Y ⁻¹' A)ᶜ) :=
    Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right
  rw [e, measureReal_union hd (hs0.compl.inter hYA.compl), ← preimage_one_eq_compl,
    measureReal_inter_eq_half hs0 h0, measureReal_inter_eq_half (hB (measurableSet_singleton 1)) h1,
    probReal_compl_eq_one_sub hYA, map_measureReal_apply hY hA, map_measureReal_apply hY hA]
  ring

theorem cor_bayes (hB : Measurable B) (hY : Measurable Y) (h0 : P (B ⁻¹' {0}) = 2⁻¹) :
    IsGreatest {p | ∃ A, MeasurableSet A ∧ p = P.real {ω | (Y ω ∈ A ↔ B ω = 0)}}
      ((1 + totalVariation ((cond P (B ⁻¹' {0})).map Y) ((cond P (B ⁻¹' {1})).map Y)) / 2) := by
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have h1 : P (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, prob_compl_eq_one_sub hs0, h0, ENNReal.one_sub_inv_two]
  have hn0 : P (B ⁻¹' {0}) ≠ 0 := by rw [h0]; simp
  have hn1 : P (B ⁻¹' {1}) ≠ 0 := by rw [h1]; simp
  have := cond_isProbabilityMeasure (μ := P) hn0
  have := cond_isProbabilityMeasure (μ := P) hn1
  obtain ⟨⟨A, hA, hTA⟩, hub⟩ := isGreatest_sub_totalVariation ((cond P (B ⁻¹' {0})).map Y)
    ((cond P (B ⁻¹' {1})).map Y)
  constructor
  · refine ⟨A, hA, ?_⟩
    rw [success_eq hB hY h0 hA, hTA]
    ring
  · rintro p ⟨A', hA', rfl⟩
    rw [success_eq hB hY h0 hA']
    have := hub ⟨A', hA', rfl⟩
    linarith

end

section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → Fin 2} {X G : Ω → EuclideanSpace ℝ (Fin d)}

theorem totalVariation_cond_lt_one (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (h0 : P (B ⁻¹' {0}) = 2⁻¹) :
    totalVariation ((cond P (B ⁻¹' {0})).map (X + G)) ((cond P (B ⁻¹' {1})).map (X + G)) < 1 := by
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have h1 : P (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, prob_compl_eq_one_sub hs0, h0, ENNReal.one_sub_inv_two]
  have hn0 : P (B ⁻¹' {0}) ≠ 0 := by rw [h0]; simp
  have hn1 : P (B ⁻¹' {1}) ≠ 0 := by rw [h1]; simp
  have := cond_isProbabilityMeasure (μ := P) hn0
  have := cond_isProbabilityMeasure (μ := P) hn1
  rw [cond_map_add_eq hB hX hG hGlaw hind 0 hn0, cond_map_add_eq hB hX hG hGlaw hind 1 hn1]
  unfold totalVariation
  have hi0 : Integrable (marginalDensity (cond P (B ⁻¹' {0})) X)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := integrable_marginalDensity hX
  have hi1 : Integrable (marginalDensity (cond P (B ⁻¹' {1})) X)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := integrable_marginalDensity hX
  rw [tvDist_withDensity_ofReal (measurable_marginalDensity (P := cond P (B ⁻¹' {0})) hX)
    (measurable_marginalDensity (P := cond P (B ⁻¹' {1})) hX)
    (marginalDensity_pos (P := cond P (B ⁻¹' {0})) hX)
    (marginalDensity_pos (P := cond P (B ⁻¹' {1})) hX) hi0 hi1]
  have hp : ∀ y, 0 < marginalDensity (cond P (B ⁻¹' {0})) X y +
      marginalDensity (cond P (B ⁻¹' {1})) X y -
      |marginalDensity (cond P (B ⁻¹' {0})) X y - marginalDensity (cond P (B ⁻¹' {1})) X y| := by
    intro y
    have q0 := marginalDensity_pos (P := cond P (B ⁻¹' {0})) hX y
    have q1 := marginalDensity_pos (P := cond P (B ⁻¹' {1})) hX y
    exact sub_pos.2 (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  have hA : Integrable (fun y ↦ marginalDensity (cond P (B ⁻¹' {0})) X y +
      marginalDensity (cond P (B ⁻¹' {1})) X y) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    hi0.add hi1
  have hA' : Integrable (fun y ↦ |marginalDensity (cond P (B ⁻¹' {0})) X y -
      marginalDensity (cond P (B ⁻¹' {1})) X y|) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (hi0.sub hi1).abs
  have hint : Integrable (fun y ↦ marginalDensity (cond P (B ⁻¹' {0})) X y +
      marginalDensity (cond P (B ⁻¹' {1})) X y -
      |marginalDensity (cond P (B ⁻¹' {0})) X y - marginalDensity (cond P (B ⁻¹' {1})) X y|)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hA.sub hA'
  have hpos : 0 < ∫ y, (marginalDensity (cond P (B ⁻¹' {0})) X y +
      marginalDensity (cond P (B ⁻¹' {1})) X y -
      |marginalDensity (cond P (B ⁻¹' {0})) X y - marginalDensity (cond P (B ⁻¹' {1})) X y|)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hp y).le) hint]
    have : Function.support (fun y ↦ marginalDensity (cond P (B ⁻¹' {0})) X y +
        marginalDensity (cond P (B ⁻¹' {1})) X y -
        |marginalDensity (cond P (B ⁻¹' {0})) X y -
          marginalDensity (cond P (B ⁻¹' {1})) X y|) = univ :=
      Set.eq_univ_of_forall fun y ↦ Function.mem_support.2 (hp y).ne'
    rw [this, measure_univ]
    exact one_pos
  rw [integral_sub hA hA', integral_add hi0 hi1,
    integral_marginalDensity (P := cond P (B ⁻¹' {0})) hX,
    integral_marginalDensity (P := cond P (B ⁻¹' {1})) hX] at hpos
  linarith

end

theorem cor_minimal_detection {a : ℝ} (ha : 0 < a) :
    IsLeast {τ | ∃ (d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : Ω → Fin 2) (X G : Ω → EuclideanSpace ℝ (Fin d))
      (A : Set (EuclideanSpace ℝ (Fin d))), Measurable B ∧ Measurable X ∧ Measurable G ∧
      P (B ⁻¹' {0}) = 2⁻¹ ∧ P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      IndepFun G (fun ω ↦ (B ω, X ω)) P ∧ MeasurableSet A ∧
      cdf (gaussianReal 0 1) a ≤ P.real {ω | ((X + G) ω ∈ A ↔ B ω = 0)} ∧
      τ = totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))}
      (minimalMixtureDistance a) := by
  constructor
  · obtain ⟨Ω, _, P, _, B, G, hB, hG, h0, hGl, hind⟩ := thm_classification.2.1
    obtain ⟨h, -, hmin⟩ := exists_mixtureDistance_eq_min ha
    have hexp := thm_classification.2.2.1 a h Ω P B G hB hG h0 hGl hind ha
    simp only at hexp
    obtain ⟨hT01, hT⟩ := hexp
    set x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun b ↦ EuclideanSpace.single 0 (if b = 0 then h + a else h - a)
    have hX : Measurable fun ω ↦ x (B ω) := (Measurable.of_discrete (f := x)).comp hB
    have hind' : IndepFun G (fun ω ↦ (B ω, x (B ω))) P :=
      hind.comp measurable_id (Measurable.of_discrete (f := fun b : Fin 2 ↦ (b, x b)))
    have hT01' : totalVariation ((cond P (B ⁻¹' {0})).map ((fun ω ↦ x (B ω)) + G))
        ((cond P (B ⁻¹' {1})).map ((fun ω ↦ x (B ω)) + G)) =
        2 * cdf (gaussianReal 0 1) a - 1 := hT01
    have hT' : totalVariation (P.map ((fun ω ↦ x (B ω)) + G))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) = mixtureDistance a h := hT
    obtain ⟨⟨A, hA, hAeq⟩, -⟩ := cor_bayes hB (hX.add hG) h0
    refine ⟨1, Ω, inferInstance, P, inferInstance, B, fun ω ↦ x (B ω), G, A, hB, hX, hG, h0,
      hGl, hind', hA, ?_, ?_⟩
    · rw [← hAeq, hT01']
      linarith
    · rw [hT', hmin]
  · rintro τ ⟨d, Ω, _, P, _, B, X, G, A, hB, hX, hG, h0, hGl, hind, hA, hsucc, rfl⟩
    have hY : Measurable (X + G) := hX.add hG
    have hb := (cor_bayes hB hY h0).2 ⟨A, hA, rfl⟩
    have hlt := totalVariation_cond_lt_one hB hX hG hGl hind h0
    rw [cdf_gaussianReal_zero_one] at hsucc
    have hpa := normalCDF_pos a
    obtain ⟨a', ha'⟩ := exists_normalCDF_eq (p := (1 + totalVariation
      ((cond P (B ⁻¹' {0})).map (X + G)) ((cond P (B ⁻¹' {1})).map (X + G))) / 2)
      ⟨by linarith, by linarith⟩
    have haa : a ≤ a' := strictMono_normalCDF.le_iff_le.1 (by rw [ha']; linarith)
    have h := thm_classification.1 d Ω P B X G a' hB hX hG h0 hGl hind (by linarith)
      (by rw [cdf_gaussianReal_zero_one, ha']; ring)
    exact (minimalMixtureDistance_mono ha haa).trans h

theorem cor_reflected : ∃ s : ℝ, (1.271773 : ℝ) < s ∧ s < 1.271774 ∧
    (0.898273 : ℝ) < cdf (gaussianReal 0 1) s ∧ cdf (gaussianReal 0 1) s < 0.898274 ∧
    (∀ a : ℝ, 0 < a → ∀ h ∈ Icc (-a) a, minimalMixtureDistance a ≤ mixtureDistance a h) ∧
    (∀ a : ℝ, 0 < a → a ≤ s → ∀ h ∈ Icc (-a) a,
      (mixtureDistance a h = minimalMixtureDistance a ↔ h = 0)) ∧
    ∀ a : ℝ, s < a → ∃ h ∈ Ioo 0 a, ∀ h' ∈ Icc (-a) a,
      (mixtureDistance a h' = minimalMixtureDistance a ↔ h' = h ∨ h' = -h) := by
  obtain ⟨z, ⟨hz, hzeq⟩, -⟩ := thm_classification.2.2.2.1
  obtain ⟨l1, l2, l3, l4, hsmall, hlarge⟩ := thm_classification.2.2.2.2 z hz hzeq
  refine ⟨_, l1, l2, l3, l4, fun a _ h hh ↦ minimalMixtureDistance_le_abs (abs_le.2 hh),
    fun a ha hle h hh ↦ ?_, fun a hlt ↦ ?_⟩
  · rcases le_total 0 h with h0 | h0
    · exact hsmall a ha hle h ⟨h0, hh.2⟩
    · rw [← mixtureDistance_neg a h, hsmall a ha hle (-h) ⟨by linarith, by linarith [hh.1]⟩,
        neg_eq_zero]
  · obtain ⟨h, hh, hmin, huniq⟩ := hlarge a hlt
    refine ⟨h, hh, fun h' hh' ↦ ⟨fun he ↦ ?_, ?_⟩⟩
    · rcases le_total 0 h' with h0 | h0
      · exact Or.inl (huniq h' ⟨h0, hh'.2⟩ he)
      · rw [← mixtureDistance_neg a h'] at he
        have := huniq (-h') ⟨by linarith, by linarith [hh'.1]⟩ he
        exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact hmin
      · rw [mixtureDistance_neg]
        exact hmin

end P0047
