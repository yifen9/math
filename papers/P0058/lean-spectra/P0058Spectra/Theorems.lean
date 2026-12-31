module

public import B0181

public section

namespace P0058Spectra

open B0178 B0181

theorem thm_flock_spectra : B0181.Statements.FlockSpectra := B0181.R0464

theorem thm_spectra_elimination : ∀ (m k : ℕ) (e d : List (DifferencePolynomial m k)),
    ∃ f : List (DifferencePolynomial (m + 1) k), f.length = e.length + 1 ∧
      (DifferenceSystem.mk (m + 1) k f []).spectrum = (DifferenceSystem.mk m k e d).spectrum :=
  B0181.R0464.1

theorem thm_spectra_descent : FiniteFieldDescent := B0181.R0464.2.1

theorem thm_spectra_operations : IsExistentialSpectrum ∅ ∧ IsExistentialSpectrum primes ∧
    ∀ s, IsExistentialSpectrum s →
      (∀ t, t ⊆ primes → (s \ t).Finite → (t \ s).Finite → IsExistentialSpectrum t) ∧
      ∀ t, IsExistentialSpectrum t → IsExistentialSpectrum (s ∪ t) ∧
        IsExistentialSpectrum (s ∩ t) :=
  ⟨B0181.R0464.2.2.1, B0181.R0464.2.2.2.1, B0181.R0464.2.2.2.2.1⟩

theorem thm_spectra_linear : ∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    0 ∉ linearCharacteristicSet M →
      (linearCharacteristicSet M).Finite ∧ linearCharacteristicSet M ⊆ flockCharacteristicSet M :=
  B0181.R0464.2.2.2.2.2.1

theorem thm_spectra_common_base : ∀ (n : ℕ) (M : Matroid (Fin n)) (l s : Set ℕ),
    HasCharacteristicSets M l s s s → HasCommonBaseFields M s :=
  B0181.R0464.2.2.2.2.2.2.1

theorem thm_spectra_equations : ∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    ∃ (m k : ℕ) (e : List (DifferencePolynomial m k)),
      (DifferenceSystem.mk m k e []).spectrum = flockCharacteristicSet M :=
  B0181.R0464.2.2.2.2.2.2.2.1

theorem thm_spectra_prescription : ∀ (s : Set ℕ), IsExistentialSpectrum s →
    ∀ l : Set ℕ,
      ((∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ HasCharacteristicSets M l s s s) →
        l.Finite ∧ l ⊆ s) ∧
      (l.Finite → l ⊆ s → HasRankThreeRealization l s) :=
  B0181.R0464.2.2.2.2.2.2.2.2

theorem thm_spectra (s : Set ℕ) :
    ((∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ flockCharacteristicSet M = s) ↔
      IsExistentialSpectrum s) ∧
    (IsExistentialSpectrum s ↔ ∃ (m k : ℕ) (e : List (DifferencePolynomial m k)),
      (DifferenceSystem.mk m k e []).spectrum = s) ∧
    (IsExistentialSpectrum s ↔ HasRankThreeRealization ∅ s) := by
  refine ⟨flockSpectra s, ⟨IsExistentialSpectrum.exists_equations, ?_⟩, ⟨fun h =>
    rankThree_of_spectrum h Set.finite_empty (Set.empty_subset _), ?_⟩⟩
  · rintro ⟨m, k, e, h⟩
    exact ⟨_, h⟩
  · rintro ⟨n, M, hE, -, h⟩
    exact (flockSpectra s).mp ⟨n, M, hE, h.2.2.2⟩

theorem thm_prescription (l s : Set ℕ) :
    ((∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ HasCharacteristicSets M l s s s) ↔
      IsExistentialSpectrum s ∧ l.Finite ∧ l ⊆ s) ∧
    (HasRankThreeRealization l s ↔ IsExistentialSpectrum s ∧ l.Finite ∧ l ⊆ s) ∧
    ∀ (n : ℕ) (M : Matroid (Fin n)), HasCharacteristicSets M l s s s →
      HasCommonBaseFields M s := by
  refine ⟨exists_equal_positive_characteristics_iff l s, ⟨?_, ?_⟩,
    fun _ _ h => commonBaseFields_of_characteristicSets h⟩
  · rintro ⟨n, M, hE, -, h⟩
    exact (exists_equal_positive_characteristics_iff l s).mp ⟨n, M, hE, h⟩
  · rintro ⟨h, hl, hls⟩
    exact rankThree_of_spectrum h hl hls

theorem cor_cofinite : ∀ t : Set ℕ, t ⊆ primes → (primes \ t).Finite →
    ∀ l : Set ℕ, l.Finite → l ⊆ t → HasRankThreeRealization l t :=
  fun _ ht hc _ hl hlt => rankThree_of_spectrum (isExistentialSpectrum_cofinite ht hc) hl hlt

theorem prop_reciprocal : B0181.Statements.CofiniteFlockSets := B0181.R0463

theorem cor_orders : B0181.Statements.OrderCharacteristicSets := B0181.R0465

theorem cor_cyclic : B0181.Statements.CyclicCharacteristicSets := B0181.R0466

theorem cor_prescription (l s : Set ℕ) :
    ((∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ HasCharacteristicSets M l s s s) ↔
      IsExistentialSpectrum s ∧ l.Finite ∧ l ⊆ s) ∧
    (HasRankThreeRealization l s ↔ IsExistentialSpectrum s ∧ l.Finite ∧ l ⊆ s) ∧
    (IsExistentialSpectrum s → RealizesFiniteChanges s) :=
  ⟨(thm_prescription l s).1, (thm_prescription l s).2.1,
    IsExistentialSpectrum.realizesFiniteChanges⟩

end P0058Spectra
