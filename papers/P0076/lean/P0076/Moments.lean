module

public import P0076.Corollaries
public import P0076.Relative

@[expose] public section

noncomputable section

namespace P0076

open B0199 B0199.Cyclic B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

def NewCorankMomentsVanish (A : CyclicRealization p F L) : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    Tendsto (fieldAverage p F L fun B => ((A.corank B : ℝ) - A.corank ⊥) ^ h) atTop (𝓝 0) ∧
    Tendsto (fun H => (∑ᶠ χ ∈ charSample p L A.badPrimes H,
        ((A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) ^ h) /
          ((charSample p L A.badPrimes H).ncard : ℝ)) atTop (𝓝 0)

def RestrictedNewCorankMomentsVanish (A : CyclicRealization p F L) : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    (∀ V : Set (IntermediateField F L), FieldLowerDensity p F L V →
      Tendsto (fun X => (∑ᶠ B ∈ {B | B ∈ cyclicFields p F L X ∧ B ∈ V},
          ((A.corank B : ℝ) - A.corank ⊥) ^ h) /
            ({B | B ∈ cyclicFields p F L X ∧ B ∈ V}.ncard : ℝ)) atTop (𝓝 0)) ∧
    ∀ U, PositiveLowerDensityP p L (charSample p L A.badPrimes) U →
      Tendsto (fun H => (∑ᶠ χ ∈ {χ | χ ∈ charSample p L A.badPrimes H ∧ χ ∈ U},
          ((A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥) ^ h) /
            ({χ | χ ∈ charSample p L A.badPrimes H ∧ χ ∈ U}.ncard : ℝ)) atTop (𝓝 0)

theorem newCorank_nonneg_field {A : CyclicRealization p F L} (hSS : SelmerShapiroP A) {X : ℝ}
    {B : IntermediateField F L} (hB : B ∈ cyclicFields p F L X) :
    0 ≤ (A.corank B : ℝ) - A.corank ⊥ := by
  obtain ⟨h1, h2⟩ := fieldCharacter_spec hB
  have e := newCorank_eq hSS _ h1
  rw [h2] at e
  rw [e]
  exact Nat.cast_nonneg _

omit [IsAlgClosure F L] in
theorem newCorank_nonneg_char {A : CyclicRealization p F L} (hSS : SelmerShapiroP A)
    {χ : PChar p F L} (hχ : χ.1 ≠ 1) : 0 ≤ (A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥ := by
  rw [newCorank_eq hSS χ hχ]
  exact Nat.cast_nonneg _

theorem positive_fields_tendsto_zero (hW : CyclicFieldsLowerBound)
    {A : CyclicRealization p F L} (hSS : SelmerShapiroP A) (hsp : SelmerSparse A) :
    Tendsto (fieldMass p F L fun B => 0 < (A.corank B : ℝ) - A.corank ⊥) atTop (𝓝 0) := by
  obtain ⟨c, hc, hev⟩ := eventually_scale_le_cyclicFields p F L hW
  have hlim := (hsp.2.comp (tendsto_supportBound (p := p) (F := F))).const_mul c⁻¹
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun X =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hev, (tendsto_supportBound (p := p) (F := F)).eventually
    (eventually_gt_atTop 1)] with X hX hX1
  simp only [Function.comp_apply]
  have hmaps : ∀ B ∈ {B | B ∈ cyclicFields p F L X ∧ 0 < (A.corank B : ℝ) - A.corank ⊥},
      fieldCharacter p L B ∈ {χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
        A.selmerTwist χ ≠ ⊥} := by
    intro B hB
    obtain ⟨h1, h2⟩ := fieldCharacter_spec hB.1
    refine ⟨discSample_subset A.badPrimes X (fieldCharacter_mem_discSample hB.1), ?_⟩
    exact selmerTwist_ne_bot_of_newCorank hSS _ h1 hB.2 (le_of_eq (by rw [h2]))
  have hsub : ({B | B ∈ cyclicFields p F L X ∧ 0 < (A.corank B : ℝ) - A.corank ⊥}.ncard : ℝ) ≤
      ({χ | χ ∈ charSample p L A.badPrimes (supportBound p F X) ∧
        A.selmerTwist χ ≠ ⊥}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn _ hmaps
      (Set.InjOn.mono (fun B hB => hB.1) (fieldCharacter_injOn X)) (hsp.1 _)
  unfold fieldMass
  refine (ratio_le_of_lower (Nat.cast_nonneg _) hc (scale_pos _ hX1) hX).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub (scale_pos _ hX1).le)
    (inv_nonneg.mpr hc.le)

theorem positive_chars_tendsto_zero (hW : CyclicFieldsLowerBound)
    {A : CyclicRealization p F L} (hSS : SelmerShapiroP A) (hsp : SelmerSparse A) :
    Tendsto (fun H => ({χ | χ ∈ charSample p L A.badPrimes H ∧
      0 < (A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥}.ncard : ℝ) /
        ((charSample p L A.badPrimes H).ncard : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hev⟩ := eventually_scale_le_charSample p F L hW A.badPrimes
  have hlim := hsp.2.const_mul c⁻¹
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun H =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hev, eventually_gt_atTop 1] with H hH hH1
  have hsub : ({χ | χ ∈ charSample p L A.badPrimes H ∧
      0 < (A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥}.ncard : ℝ) ≤
      ({χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard (s := {χ | χ ∈ charSample p L A.badPrimes H ∧
      0 < (A.corank (fieldOf p L χ) : ℝ) - A.corank ⊥})
      (t := {χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}) (fun χ hχ =>
        ⟨hχ.1, selmerTwist_ne_bot_of_newCorank hSS χ hχ.1.1 hχ.2 le_rfl⟩) (hsp.1 H)
  by_cases hf : (charSample p L A.badPrimes H).Finite
  · exact (ratio_le_of_lower (Nat.cast_nonneg _) hc (scale_pos H hH1) (hH hf)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub (scale_pos H hH1).le)
        (inv_nonneg.mpr hc.le))
  · rw [Set.Infinite.ncard hf, Nat.cast_zero, div_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (div_nonneg (Nat.cast_nonneg _)
      (scale_pos H hH1).le)

theorem newCorankMomentsVanish_of (hW : CyclicFieldsLowerBound) {A : CyclicRealization p F L}
    (hSS : SelmerShapiroP A) (hsp : SelmerSparse A) (hD : A.NewCorankMomentsBounded) :
    NewCorankMomentsVanish A := by
  intro h hh
  obtain ⟨C, G, -, -, -, hF4, -, -, -, hC4⟩ := hD
  obtain ⟨C₁, hC₁⟩ := hF4 (2 * h)
  obtain ⟨C₂, hC₂⟩ := hC4 (2 * h)
  refine ⟨tendsto_zero_of_split hh (Eventually.of_forall fun X => ?_)
    (positive_fields_tendsto_zero hW hSS hsp) hC₁ fun T hT => Eventually.of_forall fun X =>
      average_split _ _ (fun B hB => newCorank_nonneg_field hSS hB) hT hh,
    tendsto_zero_of_split hh (Eventually.of_forall fun H => ?_)
    (positive_chars_tendsto_zero hW hSS hsp) hC₂ fun T hT => Eventually.of_forall fun H =>
      average_split (charSample p L A.badPrimes H) _
        (fun χ (hχ : χ ∈ charSample p L A.badPrimes H) => newCorank_nonneg_char hSS hχ.1) hT hh⟩
  · unfold fieldAverage
    exact div_nonneg (finsum_nonneg fun B => finsum_nonneg fun hB =>
      pow_nonneg (newCorank_nonneg_field hSS hB) h) (Nat.cast_nonneg _)
  · exact div_nonneg (finsum_nonneg fun χ => finsum_nonneg fun hχ =>
      pow_nonneg (newCorank_nonneg_char hSS hχ.1) h) (Nat.cast_nonneg _)

theorem restrictedMomentsVanish_of {A : CyclicRealization p F L} (hSS : SelmerShapiroP A)
    (hV : NewCorankMomentsVanish A) : RestrictedNewCorankMomentsVanish A := by
  intro h hh
  obtain ⟨hF, hC⟩ := hV h hh
  refine ⟨fun V hVd => ?_, fun U hU => ?_⟩
  · obtain ⟨c, hc, hpos⟩ := eventually_fields_of_density hVd
    have hlim := hF.const_mul c⁻¹
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun X => div_nonneg (finsum_nonneg fun B =>
      finsum_nonneg fun hB => pow_nonneg (newCorank_nonneg_field hSS hB.1) h)
        (Nat.cast_nonneg _)) ?_ hlim
    filter_upwards [hpos] with X hX
    exact restricted_average_le hX.1 (fun B hB => pow_nonneg (newCorank_nonneg_field hSS hB) h)
      hc hX.2.1 hX.2.2
  · obtain ⟨c, hc, hev⟩ := hU
    have hlim := hC.const_mul c⁻¹
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun H => div_nonneg (finsum_nonneg fun χ =>
      finsum_nonneg fun hχ => pow_nonneg (newCorank_nonneg_char hSS hχ.1.1) h)
        (Nat.cast_nonneg _)) ?_ hlim
    filter_upwards [hev] with H hH
    unfold massIn at hH
    have e1 : {χ | χ ∈ charSample p L A.badPrimes H ∧ χ ∈ (Set.univ : Set (PChar p F L)) ∧
        χ ∈ U} = {χ | χ ∈ charSample p L A.badPrimes H ∧ χ ∈ U} := by
      ext
      simp
    have e2 : {χ | χ ∈ charSample p L A.badPrimes H ∧ χ ∈ (Set.univ : Set (PChar p F L))} =
        charSample p L A.badPrimes H := by
      ext
      simp
    rw [e1, e2] at hH
    have hN : 0 < ((charSample p L A.badPrimes H).ncard : ℝ) := by
      rcases (Nat.cast_nonneg ((charSample p L A.badPrimes H).ncard) :
        (0 : ℝ) ≤ _).lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, div_zero] at hH
        linarith
    exact restricted_average_le (Set.finite_of_ncard_pos (by exact_mod_cast hN))
      (fun χ (hχ : χ ∈ charSample p L A.badPrimes H) =>
        pow_nonneg (newCorank_nonneg_char hSS hχ.1) h) hc hN
      (by rwa [le_div_iff₀ hN] at hH)

theorem cor_moments_vanish :
    (∀ 𝒜 : CyclicRealizationClass, MomentHypotheses 𝒜 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
      ∀ A ∈ 𝒜 p F L, A.SelfDualConstituents → NewCorankMomentsVanish A) ∧
    ∀ 𝒜 : CyclicRealizationClass, GeneralMomentHypotheses 𝒜 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
      ∀ A ∈ 𝒜 p F L, NewCorankMomentsVanish A := by
  refine ⟨?_, ?_⟩
  · intro 𝒜 hE p _ hp2 F L _ _ _ _ _ A hA hS
    exact newCorankMomentsVanish_of hE.cyclicFieldCount (hE.selmerShapiro p F L A hA)
      (cor_sparse_self_dual 𝒜 hE.toSelmerHypotheses p hp2 F L A hA hS)
      (cor_moments_self_dual 𝒜 hE p hp2 F L A hA hS)
  · intro 𝒜 hE p _ hp2 F L _ _ _ _ _ A hA
    exact newCorankMomentsVanish_of hE.cyclicFieldCount (hE.selmerShapiro p F L A hA)
      (cor_sparse_general 𝒜 hE.toGeneralSelmerHypotheses p hp2 F L A hA)
      (cor_moments_general 𝒜 hE p hp2 F L A hA)

theorem cor_restricted_moments_vanish :
    (∀ 𝒜 : CyclicRealizationClass, MomentHypotheses 𝒜 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
      ∀ A ∈ 𝒜 p F L, A.SelfDualConstituents → RestrictedNewCorankMomentsVanish A) ∧
    ∀ 𝒜 : CyclicRealizationClass, GeneralMomentHypotheses 𝒜 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
      ∀ A ∈ 𝒜 p F L, RestrictedNewCorankMomentsVanish A := by
  refine ⟨?_, ?_⟩
  · intro 𝒜 hE p _ hp2 F L _ _ _ _ _ A hA hS
    exact restrictedMomentsVanish_of (hE.selmerShapiro p F L A hA)
      (cor_moments_vanish.1 𝒜 hE p hp2 F L A hA hS)
  · intro 𝒜 hE p _ hp2 F L _ _ _ _ _ A hA
    exact restrictedMomentsVanish_of (hE.selmerShapiro p F L A hA)
      (cor_moments_vanish.2 𝒜 hE p hp2 F L A hA)

end P0076
