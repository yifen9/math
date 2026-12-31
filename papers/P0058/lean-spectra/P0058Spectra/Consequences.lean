module

public import B0181

public section

namespace P0058Spectra

open B0178 B0181

theorem cor_equal_sets {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (h : linearCharacteristicSet M = flockCharacteristicSet M) :
    HasCharacteristicSets M (flockCharacteristicSet M) (flockCharacteristicSet M)
      (flockCharacteristicSet M) (flockCharacteristicSet M) ∧
      (flockCharacteristicSet M).Finite := by
  obtain ⟨hl, ha, hf, hz, hz', hfin, -⟩ :=
    hasCharacteristicSets_constraints (M := M) hE ⟨rfl, rfl, rfl, rfl⟩
  have h0 : 0 ∉ linearCharacteristicSet M := by
    intro h0
    rw [h] at h0
    exact Nat.not_prime_zero (hf h0)
  have hA : 0 ∉ algebraicCharacteristicSet M := fun h0' => h0 (hz.mpr h0')
  have hA' : 0 ∉ algebraicCharacteristicSet M✶ := fun h0' => hA (hz'.mpr h0')
  refine ⟨⟨h, Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_, rfl⟩, ?_⟩
  · intro p hp
    refine ha ⟨hp, fun he => hA ?_⟩
    rw [Set.mem_singleton_iff] at he
    rwa [he] at hp
  · intro p hp
    rw [← h] at hp
    exact (hl hp).1
  · intro p hp
    refine algebraicCharacteristicSet_dual_diff_zero_subset_flock hE ⟨hp, fun he => hA' ?_⟩
    rw [Set.mem_singleton_iff] at he
    rwa [he] at hp
  · intro p hp
    rw [← h] at hp
    exact (hl hp).2
  · rw [← h]
    exact hfin h0

theorem sum_dual_eq_mapEquiv {α : Type} {M : Matroid α} (hE : M.E = Set.univ) :
    (M.sum M✶)✶ = (M.sum M✶).mapEquiv (Equiv.sumComm α α) := by
  have he : (M.sum M✶).mapEquiv (Equiv.sumComm α α) = M✶.sum M := by
    refine Matroid.ext_isBase ?_ (fun B _ => ?_)
    · ext (a | b) <;> simp [Matroid.mapEquiv_ground_eq]
    · rw [Matroid.mapEquiv_isBase_iff, Matroid.sum_isBase_iff, Matroid.sum_isBase_iff]
      simp [Set.preimage, and_comm]
  rw [dual_sum_eq hE (by rw [Matroid.dual_ground, hE]), Matroid.dual_dual, he]

theorem cor_block_swap {l s : Set ℕ} (hs : IsExistentialSpectrum s) (hl : l.Finite)
    (hls : l ⊆ s) :
    ∃ (m : ℕ) (M : Matroid (Fin m)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M l s s s ∧ HasCharacteristicSets (M.sum M✶) l s s s ∧
        (M.sum M✶)✶ = (M.sum M✶).mapEquiv (Equiv.sumComm (Fin m) (Fin m)) := by
  obtain ⟨m, M, hE, hM, h⟩ := rankThree_of_spectrum hs hl hls
  have hE' : M✶.E = Set.univ := by rw [Matroid.dual_ground, hE]
  have h' : HasCharacteristicSets M✶ l s s s := (hasCharacteristicSets_dual hE).mpr h
  have H := HasCharacteristicSets.sum hE hE' h h'
  simp only [Set.inter_self] at H
  exact ⟨m, M, hE, hM, h, H, sum_dual_eq_mapEquiv hE⟩

theorem cor_common_field {n : ℕ} (M : Matroid (Fin n)) (p : ℕ) :
    p ∈ algebraicCharacteristicSet M ∩ algebraicCharacteristicSet M✶ ↔
      ∃ (K : Type) (_ : Field K), ringChar K = p ∧ IsAlgebraicOver M K ∧
        IsAlgebraicOver M✶ K := by
  constructor
  · rintro ⟨⟨F, _, hf, hM⟩, ⟨H, _, hh, hN⟩⟩
    have : CharP F p := hf ▸ ringChar.charP F
    have : CharP H p := hh ▸ ringChar.charP H
    rcases CharP.char_is_prime_or_zero F p with hp | hp
    · have : Fact p.Prime := ⟨hp⟩
      let := ZMod.algebra F p
      let := ZMod.algebra H p
      obtain ⟨Ω, _, _, _, _, _, _, -⟩ := exists_independent_extensions (ZMod p) F H
      have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
      exact ⟨Ω, inferInstance, ringChar.eq Ω p, IsAlgebraicOver.extendScalars hM Ω,
        IsAlgebraicOver.extendScalars hN Ω⟩
    · subst hp
      have : CharZero F := CharP.charP_to_charZero F
      have : CharZero H := CharP.charP_to_charZero H
      obtain ⟨Ω, _, _, _, _, _, _, -⟩ := exists_independent_extensions ℚ F H
      have : CharP Ω 0 := charP_of_injective_algebraMap (algebraMap F Ω).injective 0
      exact ⟨Ω, inferInstance, ringChar.eq Ω 0, IsAlgebraicOver.extendScalars hM Ω,
        IsAlgebraicOver.extendScalars hN Ω⟩
  · rintro ⟨K, _, hK, hM, hN⟩
    exact ⟨⟨K, inferInstance, hK, hM⟩, ⟨K, inferInstance, hK, hN⟩⟩

theorem prop_reciprocal_one :
    ∃ M : Matroid (Fin 47), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M ∅ primes primes primes := by
  obtain ⟨M, hE, hM, h, -⟩ := B0181.R0463 1 one_pos
  have he : {p : ℕ | p.Prime ∧ ¬ p ∣ 1} = primes := by
    ext p
    simp only [Set.mem_ofPred_eq, primes, Nat.dvd_one]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne_one⟩⟩
  rw [he] at h
  exact ⟨M, hE, hM, h⟩

theorem cor_cofinite_size {t : Set ℕ} (ht : t ⊆ primes) (hc : (primes \ t).Finite) :
    ∃ N : ℕ, 0 < N ∧ ∃ M : Matroid (Fin (116 * (N - 1) + 47)), M.E = Set.univ ∧
      IsSimpleRankThree M ∧ HasCharacteristicSets M ∅ t t t := by
  obtain ⟨N, hN, hd⟩ := exists_prime_divisors hc Set.sdiff_subset
  obtain ⟨M, hE, hM, h, -⟩ := B0181.R0463 N (Nat.pos_of_ne_zero hN)
  have he : {p : ℕ | p.Prime ∧ ¬ p ∣ N} = t := by
    ext p
    have H := Set.ext_iff.mp hd p
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff] at H ⊢
    constructor
    · rintro ⟨hp, hn⟩
      by_contra ht'
      exact hn (H.mpr ⟨hp, ht'⟩).2
    · intro hp
      exact ⟨ht hp, fun hn => (H.mp ⟨ht hp, hn⟩).2 hp⟩
  rw [he] at h
  exact ⟨N, Nat.pos_of_ne_zero hN, M, hE, hM, h⟩

theorem cor_nonidentity (K : Type) [Field K] [NumberField K] :
    frobeniusCyclicSet K {g | g ≠ 1} = {p | p.Prime ∧ ∃ σ, IsFrobeniusAt K p σ ∧ σ ≠ 1} := by
  ext p
  simp only [frobeniusCyclicSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, σ, hσ, _, _, hD⟩
    refine ⟨hp, σ, hσ, fun h1 => hD ?_⟩
    simp [h1]
  · rintro ⟨hp, σ, hσ, h1⟩
    exact ⟨hp, σ, hσ, 1, 1, by simpa using h1⟩

theorem cor_frobenius_all (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (D : Set (K ≃ₐ[ℚ] K)) (hD : (1 : K ≃ₐ[ℚ] K) ∈ D) :
    frobeniusCyclicSet K D = primes := by
  ext p
  refine ⟨fun h => h.1, fun hp => ?_⟩
  have hp' : p.Prime := hp
  have := Fact.mk hp'
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, hu⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := NumberField.RingOfIntegers K)
    (Ideal.span {(p : ℤ)}) (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have : x = 0 :=
        (algebraMap ℤ (NumberField.RingOfIntegers K)).injective_int (by rw [hx, map_zero])
      rw [this]
      exact Ideal.zero_mem _)
  have hpQ : (p : NumberField.RingOfIntegers K) ∈ Q := by
    have h1 : (p : ℤ) ∈ Q.under ℤ := by
      rw [hu]
      exact Ideal.subset_span rfl
    simpa using Ideal.mem_comap.mp h1
  have := hQ
  let : Field (NumberField.RingOfIntegers K ⧸ Q) := Ideal.Quotient.field Q
  have : CharP (NumberField.RingOfIntegers K ⧸ Q) p :=
    (CharP.charP_iff_prime_eq_zero hp').mpr (by
      rw [← map_natCast (Ideal.Quotient.mk Q)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ)
  obtain ⟨g, hg, -⟩ := exists_frobenius_at_ker hp' (Ideal.Quotient.mk Q)
  exact ⟨hp', g, hg, 0, 1, by simpa using hD⟩

end P0058Spectra
