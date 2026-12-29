module

public import P0034.Theorems
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

namespace P0034

universe u

open B0081 Polynomial TensorProduct

section General

theorem tmul_one_eq_zero_of_nsmul_eq_zero {M : Type*} [AddCommGroup M] {n : ℕ} (hn : n ≠ 0)
    {x : M} (hx : n • x = 0) : x ⊗ₜ[ℤ] (1 : ℚ) = 0 :=
  calc x ⊗ₜ[ℤ] (1 : ℚ) = x ⊗ₜ[ℤ] ((n : ℤ) • (1 / (n : ℚ))) := by
        rw [zsmul_eq_mul, Int.cast_natCast, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn)]
    _ = ((n : ℤ) • x) ⊗ₜ[ℤ] (1 / (n : ℚ)) := (TensorProduct.smul_tmul _ _ _).symm
    _ = 0 := by rw [natCast_zsmul, hx, TensorProduct.zero_tmul]

theorem cor_rat_of_padic {G : Type*} [Group G] [Finite G] {X Y : Type*} [MulAction G X]
    [MulAction G Y] [Finite X] [Finite Y]
    (h : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) G X Y) :
    IsomorphicPermutationModules ℚ G X Y := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact isomorphicPermutationModules_of_card_fixedBy_eq
    (card_fixedBy_eq_of_isomorphicPermutationModules (PadicInt 2) (h 2))

variable {k : Type u} [Field k]

theorem mem_dimensionFiltration_of_nonpos {v : GrothendieckRing k}
    (hv : v ∈ zeroDimensionalClasses k) {d : ℤ} (hd : d ≤ 0) :
    algebraMap _ (LocalizedGrothendieckRing k) v ∈ dimensionFiltration k d := by
  have h := unitPower_pow_mul_mem_dimensionFiltration (k := k) 0 d (by omega)
    (algebraMap_mem_weightedZeroDimensionalClasses hv)
  rwa [pow_zero, one_mul] at h

theorem cor_completion_of_monic {v : GrothendieckRing k} (hv : v ∈ zeroDimensionalClasses k)
    {Δ : ℤ[X]} (hΔ : Δ.Monic) (h : aeval (lefschetzClass k) Δ * v = 0) :
    (∀ d, algebraMap _ (LocalizedGrothendieckRing k) v ∈ dimensionFiltration k d) ∧
      completionMap k (algebraMap _ (LocalizedGrothendieckRing k) v) = 0 :=
  ⟨mem_dimensionFiltration_of_monic hv hΔ h,
    (completionMap_eq_zero_iff _).mpr (mem_dimensionFiltration_of_monic hv hΔ h)⟩

end General

section Galois

variable (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D] [IsGalois k D]

theorem realization_mem_zeroDimensionalClasses (y : burnsideRing (D ≃ₐ[k] D)) :
    realization k D y ∈ zeroDimensionalClasses k := by
  obtain ⟨X, Y, _, _, _, _, rfl⟩ := exists_eq_burnsideClass_sub _ y
  rw [realization_sub]
  exact sub_mem (specClass_mem_zeroDimensionalClasses _) (specClass_mem_zeroDimensionalClasses _)

theorem varietyClass_sub_eq_realization (S T : Type u) [MulAction (D ≃ₐ[k] D) S]
    [MulAction (D ≃ₐ[k] D) T] [Finite S] [Finite T] :
    varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T) =
      realization k D (burnsideClass _ S - burnsideClass _ T) :=
  (realization_sub k D S T).symm

theorem cor_filtration_nonpos (y : burnsideRing (D ≃ₐ[k] D)) {d : ℤ} (hd : d ≤ 0) :
    algebraMap _ (LocalizedGrothendieckRing k) (realization k D y) ∈ dimensionFiltration k d :=
  mem_dimensionFiltration_of_nonpos (realization_mem_zeroDimensionalClasses k D y) hd

theorem cor_filtration_nonpos_class (S T : Type u) [MulAction (D ≃ₐ[k] D) S]
    [MulAction (D ≃ₐ[k] D) T] [Finite S] [Finite T] {d : ℤ} (hd : d ≤ 0) :
    algebraMap _ (LocalizedGrothendieckRing k)
      (varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)) ∈
        dimensionFiltration k d := by
  rw [varietyClass_sub_eq_realization]
  exact cor_filtration_nonpos k D _ hd

theorem cor_completion_relation (S T : Type u) [MulAction (D ≃ₐ[k] D) S]
    [MulAction (D ≃ₐ[k] D) T] [Finite S] [Finite T]
    (h : IsomorphicPermutationModules ℤ (D ≃ₐ[k] D) S T) :
    completionMap k (algebraMap _ (LocalizedGrothendieckRing k)
      (varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T))) = 0 := by
  have H := thm_monic_relation k D S T h
  dsimp only at H
  exact (completionMap_eq_zero_iff _).mpr H.2

theorem cor_local_only (S' T' : Type u) [MulAction (D ≃ₐ[k] D) S'] [MulAction (D ≃ₐ[k] D) T']
    [Finite S'] [Finite T']
    (h' : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) (D ≃ₐ[k] D) S' T') :
    (∃ Δ : ℤ[X], Δ.Monic ∧ aeval (lefschetzClass k) Δ * (Nat.card (D ≃ₐ[k] D) •
      (varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T'))) = 0) ∧
    completionMap k (algebraMap _ (LocalizedGrothendieckRing k) (Nat.card (D ≃ₐ[k] D) •
      (varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T')))) =
        0 := by
  have H := thm_rational_local k D S' S' S' T' IsomorphicPermutationModules.refl h'
  dsimp only at H
  exact ⟨H.2.1, H.2.2.2⟩

theorem cor_square (S' T' : Type u) [MulAction (D ≃ₐ[k] D) S'] [MulAction (D ≃ₐ[k] D) T']
    [Finite S'] [Finite T']
    (h' : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) (D ≃ₐ[k] D) S' T') :
    (∃ Δ : ℤ[X], Δ.Monic ∧ aeval (lefschetzClass k) Δ *
      (varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T')) ^ 2 =
        0) ∧
    completionMap k (algebraMap _ (LocalizedGrothendieckRing k)
      ((varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T')) ^ 2)) =
        0 := by
  have H := thm_rational_local k D S' T' S' T' (cor_rat_of_padic h') h'
  dsimp only at H
  obtain ⟨⟨Δ, hΔ, h1⟩, -, h3, -⟩ := H
  rw [sq]
  exact ⟨⟨Δ, hΔ, h1⟩, h3⟩

theorem cor_card_smul_completion (S' T' : Type u) [MulAction (D ≃ₐ[k] D) S']
    [MulAction (D ≃ₐ[k] D) T'] [Finite S'] [Finite T']
    (h' : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) (D ≃ₐ[k] D) S' T') :
    Nat.card (D ≃ₐ[k] D) • completionMap k (algebraMap _ (LocalizedGrothendieckRing k)
      (varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T'))) = 0 := by
  have h := (cor_local_only k D S' T' h').2
  rwa [map_nsmul, map_nsmul] at h

theorem cor_rational_completion (S' T' : Type u) [MulAction (D ≃ₐ[k] D) S']
    [MulAction (D ≃ₐ[k] D) T'] [Finite S'] [Finite T']
    (h' : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) (D ≃ₐ[k] D) S' T') :
    completionMap k (algebraMap _ (LocalizedGrothendieckRing k)
      (varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T'))) ⊗ₜ[ℤ]
        (1 : ℚ) = 0 :=
  tmul_one_eq_zero_of_nsmul_eq_zero Nat.card_pos.ne' (cor_card_smul_completion k D S' T' h')

theorem cor_ideal_multiple :
    ∃ Δ : ℤ[X], Δ.Monic ∧ ∀ z : burnsideRing (D ≃ₐ[k] D), ∀ y ∈ integralDifferences (D ≃ₐ[k] D),
      aeval (lefschetzClass k) Δ * (realization k D z * realization k D y) = 0 ∧
        ∀ d, algebraMap _ (LocalizedGrothendieckRing k) (realization k D (z * y)) ∈
          dimensionFiltration k d := by
  obtain ⟨Δ, hΔ, hv⟩ := thm_uniform k D
  refine ⟨Δ, hΔ, fun z y hy ↦ ?_⟩
  have h := hv (z * y) (Ideal.mul_mem_left _ z hy)
  rw [map_mul] at h
  rw [map_mul]
  exact h

theorem cor_class_mul_relation :
    ∃ Δ : ℤ[X], Δ.Monic ∧ ∀ (A S T : Type u) [MulAction (D ≃ₐ[k] D) A]
      [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T] [Finite A] [Finite S] [Finite T],
      IsomorphicPermutationModules ℤ (D ≃ₐ[k] D) S T →
      aeval (lefschetzClass k) Δ * (varietyClass (finiteEtaleScheme k D A) *
        (varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T))) = 0 ∧
      ∀ d, algebraMap _ (LocalizedGrothendieckRing k) (varietyClass (finiteEtaleScheme k D A) *
        (varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T))) ∈
          dimensionFiltration k d := by
  obtain ⟨Δ, hΔ, hv⟩ := cor_ideal_multiple k D
  refine ⟨Δ, hΔ, ?_⟩
  intro A S T _ _ _ _ _ _ h
  have h' := hv (burnsideClass _ A) _ (sub_mem_integralDifferences _ h)
  rw [map_mul, realization_sub, realization_burnsideClass] at h'
  exact h'

theorem cor_uniform :
    ∃ Δ : ℤ[X], Δ.Monic ∧
      (∀ (S T : Type u) [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T] [Finite S]
        [Finite T], IsomorphicPermutationModules ℤ (D ≃ₐ[k] D) S T →
        aeval (lefschetzClass k) Δ *
          (varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)) = 0) ∧
      ∀ (S T S' T' : Type u) [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T]
        [MulAction (D ≃ₐ[k] D) S'] [MulAction (D ≃ₐ[k] D) T'] [Finite S] [Finite T] [Finite S']
        [Finite T'], IsomorphicPermutationModules ℚ (D ≃ₐ[k] D) S T →
        (∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) (D ≃ₐ[k] D) S' T') →
        aeval (lefschetzClass k) Δ *
          ((varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)) *
            (varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T'))) =
          0 ∧
        aeval (lefschetzClass k) Δ * (Nat.card (D ≃ₐ[k] D) •
          (varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T'))) =
          0 := by
  obtain ⟨Δ, hΔ, hv⟩ := thm_uniform k D
  refine ⟨Δ, hΔ, ?_, ?_⟩
  · intro S T _ _ _ _ h
    have h1 := (hv _ (sub_mem_integralDifferences _ h)).1
    rwa [realization_sub] at h1
  · intro S T S' T' _ _ _ _ _ _ _ _ h h'
    let := Fintype.ofFinite S
    let := Fintype.ofFinite T
    let := Fintype.ofFinite S'
    let := Fintype.ofFinite T'
    have h1 := (hv _ (mul_mem_integralDifferences_of_rat h h')).1
    have h2 := (hv _ (card_smul_mem_integralDifferences h')).1
    rw [map_mul, realization_sub, realization_sub] at h1
    rw [map_zsmul, realization_sub, natCast_zsmul] at h2
    exact ⟨h1, h2⟩

theorem realizationEval_orbitClass_top_eq_sum (S : Type u) [MulAction (D ≃ₐ[k] D) S]
    [Fintype S] :
    realizationEval k D (orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)) =
      ∑ i ∈ Finset.range (Fintype.card S + 1),
        realization k D ((orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)).coeff i) *
          lefschetzClass k ^ i := by
  have hdeg : (orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)).natDegree <
      Fintype.card S + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_orbitClass_eq_zero hj)
  rw [realizationEval, coe_eval₂RingHom, eval₂_eq_sum_range' _ hdeg]

theorem cor_torus_class (S : Type u) [MulAction (D ≃ₐ[k] D) S] [Fintype S] :
    letI := finiteType_torusInvariants (isStable_top_empty (k := k) (D := D) (S := S))
    specClass k (torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)) =
      ∑ i ∈ Finset.range (Fintype.card S + 1),
        realization k D ((orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)).coeff i) *
          lefschetzClass k ^ i :=
  (realizationEval_orbitClass_top (k := k) (D := D) (S := S)).symm.trans
    (realizationEval_orbitClass_top_eq_sum k D S)

omit [IsGalois k D] in
theorem cor_torus_class_marks (S : Type u) [MulAction (D ≃ₐ[k] D) S] [Fintype S]
    (K : Subgroup (D ≃ₐ[k] D)) :
    (orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)).map (markHom K) =
      orbitPolynomial K (Finset.univ : Finset S) :=
  orbitClass_top_map_markHom K

theorem cor_torus_class_congr (S T : Type u) [MulAction (D ≃ₐ[k] D) S] [Fintype S]
    [MulAction (D ≃ₐ[k] D) T] [Fintype T] (h : IsomorphicPermutationModules ℤ (D ≃ₐ[k] D) S T) :
    letI := finiteType_torusInvariants (isStable_top_empty (k := k) (D := D) (S := S))
    letI := finiteType_torusInvariants (isStable_top_empty (k := k) (D := D) (S := T))
    specClass k (torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S)) =
      specClass k (torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset T)) :=
  (realizationEval_orbitClass_top (k := k) (D := D) (S := S)).symm.trans
    ((realizationEval_orbitClass_eq h).trans realizationEval_orbitClass_top)

end Galois

end P0034
