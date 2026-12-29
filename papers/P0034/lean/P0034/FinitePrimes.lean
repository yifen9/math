module

public import P0034.Theorems

public section

namespace P0034

universe u

open B0081 Polynomial Matrix MulAction

section Burnside

variable {G : Type u} [Group G]

theorem exists_orbitMatrix_det_not_dvd_of_mem {X Y : Type*} [MulAction G X] [MulAction G Y]
    [Fintype X] [Fintype Y] [DecidableEq Y] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∈ P → IsomorphicPermutationModules (PadicInt p) G X Y)
    (e : X ≃ Y) :
    ∃ c : Quotient (orbitRel G (Y × X)) → ℤ,
      ∀ p ∈ P, ¬ (p : ℤ) ∣ ((orbitMatrix c).submatrix id e.symm).det := by
  classical
  have hloc : ∀ p ∈ P, ∃ c : Quotient (orbitRel G (Y × X)) → ZMod p,
      ((orbitMatrix c).submatrix id e.symm).det ≠ 0 := by
    intro p hp
    have := Fact.mk (hP p hp)
    obtain ⟨M, N, hM, -, h₁, -⟩ := exists_matrix_of_isomorphicPermutationModules (h p hp)
    obtain ⟨c, rfl⟩ := exists_eq_orbitMatrix hM
    refine ⟨fun ω ↦ PadicInt.toZMod (c ω), ?_⟩
    have := ((isUnit_det_of_mul_eq_one h₁ e).map PadicInt.toZMod).ne_zero
    rw [RingHom.map_det] at this
    exact this
  choose c hc using hloc
  have hcrt : ∀ ω, ∃ n : ℕ, ∀ p (hp : p ∈ P), (n : ZMod p) = c p hp ω := by
    intro ω
    let a : ℕ → ℕ := fun p ↦ if hp : p ∈ P then (c p hp ω).val else 0
    obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset a id P (fun p hp ↦ (hP p hp).ne_zero)
      (fun p hp q hq hpq ↦ (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
    refine ⟨n, fun p hp ↦ ?_⟩
    have := Fact.mk (hP p hp)
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hn p hp)]
    simp [a, hp]
  choose m hm using hcrt
  refine ⟨fun ω ↦ (m ω : ℤ), fun p hp hdvd ↦ ?_⟩
  have := Fact.mk (hP p hp)
  apply hc p hp
  have hmap : (Int.castRingHom (ZMod p)).mapMatrix
      ((orbitMatrix fun ω ↦ (m ω : ℤ)).submatrix id e.symm) =
        (orbitMatrix (c p hp)).submatrix id e.symm := by
    ext y y'
    simp [orbitMatrix, hm _ p hp]
  rw [← hmap, ← RingHom.map_det, eq_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd

theorem cor_finite_primes (S T : Type u) [MulAction G S] [MulAction G T] [Finite S] [Finite T]
    (h : IsomorphicPermutationModules ℚ G S T) :
    ∃ P : Finset ℕ, 2 ∈ P ∧ (∀ p ∈ P, p.Prime) ∧
      ∀ (S' T' : Type u) [MulAction G S'] [MulAction G T'] [Finite S'] [Finite T'],
        (∀ (p : ℕ) [Fact p.Prime], p ∈ P → IsomorphicPermutationModules (PadicInt p) G S' T') →
        (burnsideClass G S - burnsideClass G T) * (burnsideClass G S' - burnsideClass G T') ∈
          integralDifferences G := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  obtain ⟨f, e₁, hf, ha⟩ := hasNonsingularIntertwiner_of_rat h
  set a := (f.submatrix id e₁.symm).det
  have hne : 2 * a.natAbs ≠ 0 := mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have h2 : 2 ∈ (2 * a.natAbs).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right _ _, hne⟩
  refine ⟨(2 * a.natAbs).primeFactors, h2, fun p hp ↦ Nat.prime_of_mem_primeFactors hp,
    fun S' T' _ _ _ _ h₂ ↦ ?_⟩
  let := Fintype.ofFinite S'
  let := Fintype.ofFinite T'
  obtain ⟨f', hf', hf'f, hff'⟩ := exists_equivariant_mul_eq_smul_one hf e₁ ha
  let e₂ := Fintype.equivOfCardEq (card_eq_of_isomorphicPermutationModules (h₂ 2 h2))
  obtain ⟨c, hc⟩ := exists_orbitMatrix_det_not_dvd_of_mem (2 * a.natAbs).primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) h₂ e₂
  have hb : ((orbitMatrix c).submatrix id e₂.symm).det ≠ 0 := fun h0 ↦
    hc 2 h2 (by rw [h0]; exact dvd_zero _)
  obtain ⟨g', hg', hg'g, hgg'⟩ :=
    exists_equivariant_mul_eq_smul_one (isEquivariantMatrix_orbitMatrix c) e₂ hb
  have hcop : IsCoprime a ((orbitMatrix c).submatrix id e₂.symm).det := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    refine Nat.coprime_of_dvd fun p hp hpa hpb ↦ hc p
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpa 2, hne⟩) ?_
    exact Int.natCast_dvd.mpr hpb
  obtain ⟨u, v, huv⟩ := hcop
  have hiso := isomorphicPermutationModules_of_bezout hf hf' (isEquivariantMatrix_orbitMatrix c)
    hg' hf'f hff' hg'g hgg' huv
  have := sub_mem_integralDifferences G hiso
  rw [burnsideClass_sum, burnsideClass_sum, burnsideClass_prod, burnsideClass_prod,
    burnsideClass_prod, burnsideClass_prod] at this
  convert this using 1
  ring

end Burnside

theorem cor_finite_primes_card (G : Type u) [Group G] [Finite G] :
    ∃ P : Finset ℕ, 2 ∈ P ∧ (∀ p ∈ P, p.Prime) ∧
      ∀ (S' T' : Type u) [MulAction G S'] [MulAction G T'] [Finite S'] [Finite T'],
        (∀ (p : ℕ) [Fact p.Prime], p ∈ P → IsomorphicPermutationModules (PadicInt p) G S' T') →
        (Nat.card G : ℤ) • (burnsideClass G S' - burnsideClass G T') ∈ integralDifferences G := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (negativeCosets G)
  let := Fintype.ofFinite (positiveCosets G)
  obtain ⟨P, h2, hP, hmul⟩ := cor_finite_primes (negativeCosets G) (positiveCosets G)
    (isomorphicPermutationModules_of_card_fixedBy_eq (k := ℚ) card_fixedBy_negativeCosets)
  refine ⟨P, h2, hP, fun S' T' _ _ _ _ h' ↦ ?_⟩
  let := Fintype.ofFinite S'
  let := Fintype.ofFinite T'
  rw [← sub_mul_eq_card_smul _ fun g ↦ ?_]
  · exact hmul S' T' h'
  · rw [AddSubgroupClass.coe_sub, coe_burnsideClass, coe_burnsideClass, Pi.sub_apply,
      marks_zpowers, marks_zpowers,
      card_fixedBy_eq_of_isomorphicPermutationModules (PadicInt 2) (h' 2 h2) g, sub_self]

section Galois

variable (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D] [IsGalois k D]

theorem cor_finite_primes_relation (S T : Type u) [MulAction (D ≃ₐ[k] D) S]
    [MulAction (D ≃ₐ[k] D) T] [Finite S] [Finite T]
    (h : IsomorphicPermutationModules ℚ (D ≃ₐ[k] D) S T) :
    ∃ P : Finset ℕ, 2 ∈ P ∧ (∀ p ∈ P, p.Prime) ∧
      ∀ (S' T' : Type u) [MulAction (D ≃ₐ[k] D) S'] [MulAction (D ≃ₐ[k] D) T'] [Finite S']
        [Finite T'], (∀ (p : ℕ) [Fact p.Prime], p ∈ P →
          IsomorphicPermutationModules (PadicInt p) (D ≃ₐ[k] D) S' T') →
        (∃ Δ : ℤ[X], Δ.Monic ∧ aeval (lefschetzClass k) Δ *
          ((varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)) *
            (varietyClass (finiteEtaleScheme k D S') -
              varietyClass (finiteEtaleScheme k D T'))) = 0) ∧
        completionMap k (algebraMap _ (LocalizedGrothendieckRing k)
          ((varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)) *
            (varietyClass (finiteEtaleScheme k D S') -
              varietyClass (finiteEtaleScheme k D T')))) = 0 := by
  obtain ⟨P, h2, hP, hmul⟩ := cor_finite_primes S T h
  obtain ⟨Δ, hΔ, hv⟩ := exists_monic_forall_integralDifferences k D
  refine ⟨P, h2, hP, fun S' T' _ _ _ _ h' ↦ ?_⟩
  have h₁ := hv _ (hmul S' T' h')
  rw [map_mul, realization_sub, realization_sub] at h₁
  exact ⟨⟨Δ, hΔ, h₁.1⟩, (completionMap_eq_zero_iff _).mpr h₁.2⟩

theorem cor_finite_primes_card_relation :
    ∃ P : Finset ℕ, 2 ∈ P ∧ (∀ p ∈ P, p.Prime) ∧
      ∀ (S' T' : Type u) [MulAction (D ≃ₐ[k] D) S'] [MulAction (D ≃ₐ[k] D) T'] [Finite S']
        [Finite T'], (∀ (p : ℕ) [Fact p.Prime], p ∈ P →
          IsomorphicPermutationModules (PadicInt p) (D ≃ₐ[k] D) S' T') →
        (∃ Δ : ℤ[X], Δ.Monic ∧ aeval (lefschetzClass k) Δ * (Nat.card (D ≃ₐ[k] D) •
          (varietyClass (finiteEtaleScheme k D S') -
            varietyClass (finiteEtaleScheme k D T'))) = 0) ∧
        completionMap k (algebraMap _ (LocalizedGrothendieckRing k) (Nat.card (D ≃ₐ[k] D) •
          (varietyClass (finiteEtaleScheme k D S') -
            varietyClass (finiteEtaleScheme k D T')))) = 0 ∧
        Nat.card (D ≃ₐ[k] D) • completionMap k (algebraMap _ (LocalizedGrothendieckRing k)
          (varietyClass (finiteEtaleScheme k D S') -
            varietyClass (finiteEtaleScheme k D T'))) = 0 := by
  obtain ⟨P, h2, hP, hcard⟩ := cor_finite_primes_card (D ≃ₐ[k] D)
  obtain ⟨Δ, hΔ, hv⟩ := exists_monic_forall_integralDifferences k D
  refine ⟨P, h2, hP, fun S' T' _ _ _ _ h' ↦ ?_⟩
  have h₂ := hv _ (hcard S' T' h')
  rw [map_zsmul, realization_sub, natCast_zsmul] at h₂
  have h₃ := (completionMap_eq_zero_iff _).mpr h₂.2
  refine ⟨⟨Δ, hΔ, h₂.1⟩, h₃, ?_⟩
  rwa [map_nsmul, map_nsmul] at h₃

end Galois

end P0034
