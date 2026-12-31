module

public import P0068.Relative

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements

theorem cor_sharpValues :
    (∃ G H : Graph, G.n = 9630 ∧ H.n = 27494 ∧ HasFourOutcomeMeasurement G H ∧
      EntanglementAssisted G H ∧ ¬ QuantumCohomomorphism G H ∧
      ¬ CommutingQuantumCohomomorphism G H ∧
      5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
      relativeCapacity ClassicalCohomomorphism haemersBound H = 5 ∧
      ∀ E : Set ℕ, E.Nonempty → fittingRate H E = 5) ∧
    ∃ L : Graph, L.n = 27494 ∧
      shannonCapacity QuantumCohomomorphism L ≤ shannonCapacity CommutingQuantumCohomomorphism L ∧
      shannonCapacity CommutingQuantumCohomomorphism L ≤ 9630 ∧
      9630 ≤ shannonCapacity EntanglementAssisted L := by
  obtain ⟨G, H, hg, hh, hp, ⟨hqc, hI, -⟩, he, hq, hbG, -, hf, -, -, -⟩ :=
    thm_strictSpectrumInclusion.2.2.2.2
  have hcH : relativeCapacity ClassicalCohomomorphism haemersBound H ≤ 5 :=
    (relativeCapacity_le_fractional H).trans hf.le
  have hlow : ∀ E : Set ℕ, E.Nonempty → (5 : ℝ) ≤ fittingRate H E := fun E hE => by
    simpa [hI] using idempotent_le_fittingRate hE H
  have hup : ∀ E : Set ℕ, fittingRate H E ≤ 5 := fun E => (conversionRate_le E H).trans hcH
  refine ⟨⟨G, H, hg, hh, hp, he, hq, hqc, hbG.trans_le (conversionRate_le Set.univ G),
    le_antisymm hcH ((hlow Set.univ Set.univ_nonempty).trans (conversionRate_le Set.univ H)),
    fun E hE => le_antisymm (hup E) (hlow E hE)⟩, ?_⟩
  obtain ⟨L, hL, -, -, hea, -, -, hfL, -⟩ := thm_oneShotSeparation.2
  obtain ⟨hq', hqc', -⟩ := thm_capacityGap.1 L
  refine ⟨L, hL, hq', hqc'.trans hfL.le, ?_⟩
  simpa [hea] using entanglementAssistedIndependenceNumber_le_capacity L

end P0068

end
