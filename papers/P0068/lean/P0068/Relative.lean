module

public import P0068.Theorems

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements

theorem cor_relativeMinima (G : Graph) :
    IsLeast (dominatedValues ClassicalCohomomorphism (fractionalHaemersBound ℂ) G)
        (relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      IsLeast (dominatedValues QuantumCohomomorphism (fractionalHaemersBound ℂ) G)
        (relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
      ∀ k : ℕ, relativeCapacity ClassicalCohomomorphism haemersBound (strongPower G k) =
        relativeCapacity ClassicalCohomomorphism haemersBound G ^ k := by
  have hf := fractionalHaemersBound_mem_quantumSpectrum
  have hc := quantumSpectrum_subset_classicalSpectrum hf
  have h1 := thm_relativeCapacityFormula.1.1 _ (Or.inl rfl) _ hc G
  have h2 := thm_relativeCapacityFormula.1.1 _ (Or.inr rfl) _ hf G
  rw [thm_relativeCapacityFormula.2.2.1 G ClassicalCohomomorphism (fractionalHaemersBound ℂ)
    le_rfl (classical_le_quantum.trans quantum_le_idempotent) le_rfl
    fractionalHaemersBound_le_haemersBound] at h1
  rw [thm_relativeCapacityFormula.2.2.1 G QuantumCohomomorphism (fractionalHaemersBound ℂ)
    classical_le_quantum quantum_le_idempotent le_rfl fractionalHaemersBound_le_haemersBound] at h2
  exact ⟨h1, h2, relativeCapacity_power G⟩

theorem cor_minimalPoint_quantum (φ : Graph → ℝ)
    (hφ : φ ∈ asymptoticSpectrum ClassicalCohomomorphism) (hf : φ ≤ fractionalHaemersBound ℂ)
    (hmin : ∀ ψ ∈ asymptoticSpectrum ClassicalCohomomorphism, ψ ≤ φ → ψ = φ) :
    φ ∈ asymptoticSpectrum QuantumCohomomorphism := by
  obtain ⟨ψ, hψ, hle⟩ := thm_relativeCapacityFormula.1.2 φ hφ hf
  rw [← hmin ψ (quantumSpectrum_subset_classicalSpectrum hψ) hle]
  exact hψ

theorem fittingRate_nonneg (G : Graph) (E : Set ℕ) : 0 ≤ fittingRate G E := by
  show 0 ≤ sSup (conversionValues G E)
  exact le_csSup ⟨_, conversionValues_bdd G E⟩ (Or.inl rfl)

theorem fittingRate_mono (G : Graph) {E F : Set ℕ} (hEF : E ⊆ F) :
    fittingRate G E ≤ fittingRate G F := by
  show sSup (conversionValues G E) ≤ sSup (conversionValues G F)
  refine csSup_le_csSup ⟨_, conversionValues_bdd G F⟩ ⟨0, Or.inl rfl⟩ ?_
  rintro _ (rfl | ⟨n, m, h, hn, hm, he, hd, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨n, m, h, hn, hm, hEF he, hd, rfl⟩

theorem relativeCapacity_le_fractional (G : Graph) :
    relativeCapacity ClassicalCohomomorphism haemersBound G ≤ fractionalHaemersBound ℂ G := by
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  exact relativeCapacity_le_spectralPoint hf hf fractionalHaemersBound_le_haemersBound G

theorem cor_rateChain (G : Graph) {E F : Set ℕ} (hEF : E ⊆ F) :
    0 ≤ fittingRate G E ∧ fittingRate G E ≤ fittingRate G F ∧
      fittingRate G F ≤ fittingRate G Set.univ ∧
      fittingRate G Set.univ ≤ relativeCapacity ClassicalCohomomorphism haemersBound G ∧
      relativeCapacity ClassicalCohomomorphism haemersBound G ≤ fractionalHaemersBound ℂ G :=
  ⟨fittingRate_nonneg G E, fittingRate_mono G hEF, fittingRate_mono G (Set.subset_univ F),
    conversionRate_le Set.univ G, relativeCapacity_le_fractional G⟩

theorem cor_rootedConversions (G : Graph) (hG : 0 < G.n) {E : Set ℕ} (hE : 0 ∈ E) :
    IsLUB {x : ℝ | ∃ k n m t : ℕ, 0 < k ∧ 0 < n ∧ 0 < m ∧ t ∈ E ∧
      IsFittingPencilDegeneration (strongPower G k) n m t ∧ x = ((m : ℝ) / n) ^ (k : ℝ)⁻¹}
      (relativeCapacity ClassicalCohomomorphism haemersBound G) :=
  fittingRates_isLUB G hG hE

theorem cor_rootedConversions_nonempty (G : Graph) (hG : 0 < G.n) {E : Set ℕ}
    (hE : E.Nonempty) :
    IsLUB {x : ℝ | ∃ k n m t : ℕ, 0 < k ∧ 0 < n ∧ 0 < m ∧ t ∈ E ∧
      IsFittingPencilDegeneration (strongPower G k) n m t ∧ x = ((m : ℝ) / n) ^ (k : ℝ)⁻¹}
      (relativeCapacity ClassicalCohomomorphism haemersBound G) := by
  obtain ⟨t, ht⟩ := hE
  refine ⟨fun _ hx => le_relativeCapacity_of_rate hx, fun b hb => ?_⟩
  refine le_of_upperBounds_fittingRates (E := {0}) (Set.mem_singleton 0) (fun x hx => hb ?_) hG
  obtain ⟨k, n, m, h, hk, hn, hm, h0, hd, rfl⟩ := hx
  rw [Set.mem_singleton_iff] at h0
  subst h0
  exact ⟨k, n, m, t, hk, hn, hm, ht, shift_degeneration hd t, rfl⟩

end P0068

end
