module

public import P0076.Averages

@[expose] public section

noncomputable section

namespace P0076

open B0199 B0199.Cyclic B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

variable (p F L) in
def FieldLowerDensity (V : Set (IntermediateField F L)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c ≤ fieldMass p F L (· ∈ V) X

variable (p F L) in
def fieldMassIn (V : Set (IntermediateField F L)) (P : IntermediateField F L → Prop) (X : ℝ) :
    ℝ :=
  ({B | B ∈ cyclicFields p F L X ∧ B ∈ V ∧ P B}.ncard : ℝ) /
    ({B | B ∈ cyclicFields p F L X ∧ B ∈ V}.ncard : ℝ)

omit [Fact p.Prime] in
theorem eventually_fields_of_density {V : Set (IntermediateField F L)}
    (hV : FieldLowerDensity p F L V) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop,
      (cyclicFields p F L X).Finite ∧ 0 < ((cyclicFields p F L X).ncard : ℝ) ∧
        c * ((cyclicFields p F L X).ncard : ℝ) ≤
          ({B | B ∈ cyclicFields p F L X ∧ B ∈ V}.ncard : ℝ) := by
  obtain ⟨c, hc, hev⟩ := hV
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with X hX
  unfold fieldMass at hX
  have hN : 0 < ((cyclicFields p F L X).ncard : ℝ) := by
    rcases (Nat.cast_nonneg ((cyclicFields p F L X).ncard) : (0 : ℝ) ≤ _).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, div_zero] at hX
      linarith
  exact ⟨Set.finite_of_ncard_pos (by exact_mod_cast hN), hN, by rwa [le_div_iff₀ hN] at hX⟩

omit [Fact p.Prime] in
theorem tendsto_fieldMassIn_one {P : IntermediateField F L → Prop}
    {V : Set (IntermediateField F L)} (hP : Tendsto (fieldMass p F L P) atTop (𝓝 1))
    (hV : FieldLowerDensity p F L V) : Tendsto (fieldMassIn p F L V P) atTop (𝓝 1) := by
  obtain ⟨c, hc, hpos⟩ := eventually_fields_of_density hV
  have hbad : Tendsto (fun X => ({B | B ∈ cyclicFields p F L X ∧ ¬ P B}.ncard : ℝ) /
      ((cyclicFields p F L X).ncard : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => 1 - fieldMass p F L P X) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hP
    refine h1.congr' ?_
    filter_upwards [hpos] with X hX
    obtain ⟨hfin, hN, -⟩ := hX
    have hsplit := ncard_filter_add hfin P
    unfold fieldMass
    rw [eq_div_iff hN.ne', sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']
    linarith
  change Tendsto (fun X => ({B | B ∈ cyclicFields p F L X ∧ B ∈ V ∧ P B}.ncard : ℝ) /
    ({B | B ∈ cyclicFields p F L X ∧ B ∈ V}.ncard : ℝ)) atTop (𝓝 1)
  have hlim := hbad.const_mul c⁻¹
  rw [mul_zero] at hlim
  refine tendsto_ratio_one ?_ ?_
  · filter_upwards [hpos] with X hX
    exact lt_of_lt_of_le (mul_pos hc hX.2.1) hX.2.2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hpos] with X hX
    obtain ⟨hfin, hN, hcs⟩ := hX
    have hV0 := lt_of_lt_of_le (mul_pos hc hN) hcs
    have hsplit := ncard_filter_add
      (hfin.subset (t := {B | B ∈ cyclicFields p F L X ∧ B ∈ V}) fun B hB => hB.1) P
    have e : {x | x ∈ {B | B ∈ cyclicFields p F L X ∧ B ∈ V} ∧ P x} =
        {B | B ∈ cyclicFields p F L X ∧ B ∈ V ∧ P B} := by
      ext
      simp [and_assoc]
    rw [e] at hsplit
    refine div_nonneg ?_ hV0.le
    linarith [Nat.cast_nonneg (α := ℝ)
      {x | x ∈ {B | B ∈ cyclicFields p F L X ∧ B ∈ V} ∧ ¬ P x}.ncard]
  · filter_upwards [hpos] with X hX
    obtain ⟨hfin, hN, hcs⟩ := hX
    have hV0 := lt_of_lt_of_le (mul_pos hc hN) hcs
    have hsplit := ncard_filter_add
      (hfin.subset (t := {B | B ∈ cyclicFields p F L X ∧ B ∈ V}) fun B hB => hB.1) P
    have e : {x | x ∈ {B | B ∈ cyclicFields p F L X ∧ B ∈ V} ∧ P x} =
        {B | B ∈ cyclicFields p F L X ∧ B ∈ V ∧ P B} := by
      ext
      simp [and_assoc]
    rw [e] at hsplit
    have hsub : ({x | x ∈ {B | B ∈ cyclicFields p F L X ∧ B ∈ V} ∧ ¬ P x}.ncard : ℝ) ≤
        ({B | B ∈ cyclicFields p F L X ∧ ¬ P B}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard
        (s := {x | x ∈ {B | B ∈ cyclicFields p F L X ∧ B ∈ V} ∧ ¬ P x})
        (t := {B | B ∈ cyclicFields p F L X ∧ ¬ P B}) (fun B hB => ⟨hB.1.1, hB.2⟩)
        (hfin.subset (t := {B | B ∈ cyclicFields p F L X ∧ ¬ P B}) fun B hB => hB.1)
    have hc0 := hc.ne'
    have hN0 := hN.ne'
    rw [show ({B | B ∈ cyclicFields p F L X ∧ B ∈ V}.ncard : ℝ) -
        ({B | B ∈ cyclicFields p F L X ∧ B ∈ V ∧ P B}.ncard : ℝ) =
        ({x | x ∈ {B | B ∈ cyclicFields p F L X ∧ B ∈ V} ∧ ¬ P x}.ncard : ℝ) by linarith,
      div_le_iff₀ hV0]
    calc ({x | x ∈ {B | B ∈ cyclicFields p F L X ∧ B ∈ V} ∧ ¬ P x}.ncard : ℝ)
        ≤ ({B | B ∈ cyclicFields p F L X ∧ ¬ P B}.ncard : ℝ) := hsub
      _ = c⁻¹ * (({B | B ∈ cyclicFields p F L X ∧ ¬ P B}.ncard : ℝ) /
          ((cyclicFields p F L X).ncard : ℝ)) * (c * ((cyclicFields p F L X).ncard : ℝ)) := by
        field_simp
      _ ≤ c⁻¹ * (({B | B ∈ cyclicFields p F L X ∧ ¬ P B}.ncard : ℝ) /
          ((cyclicFields p F L X).ncard : ℝ)) *
            ({B | B ∈ cyclicFields p F L X ∧ B ∈ V}.ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)

theorem cor_relative_stability :
    (∀ (𝒜 : CyclicRealizationClass) (𝒞 : CurveRealizationClass), StabilityHypotheses 𝒜 𝒞 →
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
        (k l : ℕ) (A : Fin k → CyclicRealization p F L) (X : Fin l → CurveRealization p F L),
        (∀ i, A i ∈ 𝒜 p F L) → (∀ i, (A i).SelfDualConstituents) → (∀ j, X j ∈ 𝒞 p F L) →
        (∀ j, (X j).jacobian.SelfDualConstituents) →
        ∀ V : Set (IntermediateField F L), FieldLowerDensity p F L V →
          Tendsto (fieldMassIn p F L V fun B => (∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
            (A i).corank B = (A i).corank ⊥) ∧ ∀ j,
              {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} =
                {x | ∀ g : Gal(L/F), g • x = x}) atTop (𝓝 1)) ∧
    ∀ (𝒜 : CyclicRealizationClass) (𝒞 : CurveRealizationClass),
      GeneralStabilityHypotheses 𝒜 𝒞 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
        (k l : ℕ) (A : Fin k → CyclicRealization p F L) (X : Fin l → CurveRealization p F L),
        (∀ i, A i ∈ 𝒜 p F L) → (∀ j, X j ∈ 𝒞 p F L) →
        ∀ V : Set (IntermediateField F L), FieldLowerDensity p F L V →
          Tendsto (fieldMassIn p F L V fun B => (∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
            (A i).corank B = (A i).corank ⊥) ∧ ∀ j,
              {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} =
                {x | ∀ g : Gal(L/F), g • x = x}) atTop (𝓝 1) := by
  refine ⟨?_, ?_⟩
  · intro 𝒜 𝒞 hE p _ hp2 F L _ _ _ _ _ k l A X hA hS hX hXS V hV
    exact tendsto_fieldMassIn_one
      (thm_diophantine_stability.1 𝒜 𝒞 hE p hp2 F L k l A X hA hS hX hXS) hV
  · intro 𝒜 𝒞 hE p _ hp2 F L _ _ _ _ _ k l A X hA hX V hV
    exact tendsto_fieldMassIn_one (thm_diophantine_stability.2 𝒜 𝒞 hE p hp2 F L k l A X hA hX) hV

end P0076
