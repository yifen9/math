module

public import P0074.Theorems

public section

namespace P0074

open B0193 B0193.Statements NumberField

noncomputable abbrev axisScalarQuotient {p : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D]
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D)
    (h : ∀ i, FiniteDimensional K (axisField q i)) (s i : ℕ) :=
  letI := h i
  letI : NumberField (axisField q i) := NumberField.of_module_finite K _
  Additive (PrimaryClasses p (axisField q i)) ⧸
    multiples s ℤ (Additive (PrimaryClasses p (axisField q i)))

theorem mem_multiples_iff {M : Type} [AddCommGroup M] (s : ℕ) (y : M) :
    y ∈ multiples s ℤ M ↔ ∃ b : M, s • b = y := by
  rw [multiples, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, natCast_zsmul]

theorem lt_pow_self_of_prime (p : ℕ) [hp : Fact p.Prime] (C : ℕ) : C < p ^ C :=
  Nat.lt_pow_self hp.out.one_lt

theorem classTraceCokernel_finite {K L : Type} [Field K] [Field L] [Algebra K L]
    [NumberField L] (p r : ℕ) (σ : L ≃ₐ[K] L) : Finite (classTraceCokernel p r σ) :=
  Finite.of_surjective (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _)

theorem classAction_one {K L : Type} [Field K] [Field L] [Algebra K L]
    [NumberField L] (p : ℕ) (σ : L ≃ₐ[K] L) (hσ : σ = 1) : classAction p σ = 1 := by
  subst hσ
  refine DFunLike.ext _ _ fun x => ?_
  apply Additive.toMul.injective
  apply Subtype.ext
  change ClassGroup.mulEquiv (MulSemiringAction.toRingEquiv (L ≃ₐ[K] L) (𝓞 L) 1)
    (Additive.toMul x).val = (Additive.toMul x).val
  rw [ClassGroup.mulEquiv_apply]
  convert ClassGroup.map_id (Additive.toMul x).val
  ext z
  exact congrArg Subtype.val (one_smul (L ≃ₐ[K] L) z)

theorem classTrace_range_one {K L : Type} [Field K] [Field L] [Algebra K L]
    [NumberField L] (p s : ℕ) (σ : L ≃ₐ[K] L) (hσ : σ = 1) :
    (classTrace p s σ).range =
      (multiples s ℤ (Additive (PrimaryClasses p L))).toAddSubgroup := by
  ext y
  rw [Submodule.mem_toAddSubgroup, mem_multiples_iff]
  have e : ∀ b, classTrace p s σ b = s • b := by
    intro b
    simp [classTrace, classAction_one p σ hσ]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, (e b).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, e b⟩

theorem traceImage_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p s : ℕ)
    (H : Subgroup (Ω ≃ₐ[K] Ω)) :
    traceImage p s H (MulAut.conj (1 : Ω ≃ₐ[K] Ω)).toMonoidHom =
      (multiples s ℤ (unramifiedModule K Ω p H)).toAddSubgroup := by
  have fix : ∀ (g : Ω ≃ₐ[K] Ω) (i : ℕ),
      ((MulAut.conj (1 : Ω ≃ₐ[K] Ω)).toMonoidHom)^[i] g = g := by
    intro g i
    exact Function.iterate_fixed (by simp) i
  apply le_antisymm
  · unfold traceImage
    rw [AddSubgroup.closure_le]
    rintro _ ⟨x, y, hy, rfl⟩
    have e : ∀ i, y i = x := fun i => Subtype.ext ((hy i).trans (fix x.val i))
    simp only [e, Finset.sum_const, Finset.card_range]
    exact (mem_multiples_iff s _).mpr ⟨_, rfl⟩
  · intro z hz
    obtain ⟨b, rfl⟩ := (mem_multiples_iff s z).mp hz
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul b)
    have e : (Additive.ofMul (QuotientGroup.mk x) : unramifiedModule K Ω p H) = b :=
      congrArg Additive.ofMul hx
    apply AddSubgroup.subset_closure
    refine ⟨x, fun _ => x, fun i => (fix x.val i).symm, ?_⟩
    simp only [Finset.sum_const, Finset.card_range, e]

theorem cor_bounded_trace_orders : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∀ n, axisRamification q n → ∀ (τ : Ω ≃ₐ[K] Ω) (r : ℕ),
    ∃ h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i),
      let Y := traceCokernel p r q.ker (MulAut.conj τ).toMonoidHom
      let B := axisClassCokernel q h τ r
      (∀ i, Finite (B i) ∧ 0 < Nat.card (B i)) ∧
      (Finite Y ↔ ∃ C : ℕ, ∀ i, Nat.card (B i) ≤ C) ∧
      (Infinite Y → ∀ k, p ^ k * Nat.card (B n) ≤ Nat.card (B (n + k))) := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw n hn τ r
  obtain ⟨h, h1, h2, h3⟩ := thm_class_trace_orders p K Ω D q cq sq hw n hn τ r
  refine ⟨h, ?_⟩
  dsimp only
  have hf : ∀ i, Finite (axisClassCokernel q h τ r i) := by
    intro i
    let := (h i).1
    let := (h i).2
    let : NumberField (axisField q i) := NumberField.of_module_finite K _
    exact classTraceCokernel_finite p r (τ.restrictNormal (axisField q i))
  have hpos : ∀ i, 0 < Nat.card (axisClassCokernel q h τ r i) := fun i => by
    have := hf i
    exact Nat.card_pos
  have hg : Infinite (traceCokernel p r q.ker (MulAut.conj τ).toMonoidHom) → ∀ k,
      p ^ k * Nat.card (axisClassCokernel q h τ r n) ≤
        Nat.card (axisClassCokernel q h τ r (n + k)) := by
    intro hy k
    induction k with
    | zero => simp
    | succ k ih =>
      calc p ^ (k + 1) * Nat.card (axisClassCokernel q h τ r n)
          = p * (p ^ k * Nat.card (axisClassCokernel q h τ r n)) := by ring
        _ ≤ p * Nat.card (axisClassCokernel q h τ r (n + k)) := Nat.mul_le_mul_left _ ih
        _ ≤ Nat.card (axisClassCokernel q h τ r (n + k + 1)) := h3 hy (n + k) (by omega)
  refine ⟨fun i => ⟨hf i, hpos i⟩, ⟨?_, ?_⟩, hg⟩
  · intro hy
    obtain ⟨k, hk, he⟩ := h1.mp hy
    refine ⟨∑ i ∈ Finset.range k, Nat.card (axisClassCokernel q h τ r i) +
      Nat.card (traceCokernel p r q.ker (MulAut.conj τ).toMonoidHom), fun i => ?_⟩
    by_cases hi : i < k
    · have := Finset.single_le_sum (f := fun i => Nat.card (axisClassCokernel q h τ r i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
      omega
    · rw [h2 k hk he i (by omega)]
      omega
  · rintro ⟨C, hC⟩
    by_contra hy
    have hi : Infinite (traceCokernel p r q.ker (MulAut.conj τ).toMonoidHom) :=
      not_finite_iff_infinite.mp hy
    have a := hg hi C
    have b := hC (n + C)
    have c := hpos n
    have d := lt_pow_self_of_prime p C
    have e : p ^ C ≤ p ^ C * Nat.card (axisClassCokernel q h τ r n) :=
      Nat.le_mul_of_pos_right _ c
    omega

theorem cor_scalar_quotients : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∀ n, axisRamification q n → ∀ j : ℕ,
    ∃ h : ∀ i, FiniteDimensional K (axisField q i),
      let Y := unramifiedModule K Ω p q.ker
      let Z := Y ⧸ multiples (p ^ j) ℤ Y
      let B := axisScalarQuotient q h (p ^ j)
      (Finite Z ↔ ∃ k ≥ n, Nat.card (B k) = Nat.card (B (k + 1))) ∧
      (∀ k ≥ n, Nat.card (B k) = Nat.card (B (k + 1)) →
        ∀ i ≥ k, Nat.card (B i) = Nat.card Z) ∧
      (Infinite Z → ∀ k ≥ n, p * Nat.card (B k) ≤ Nat.card (B (k + 1))) := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw n hn j
  obtain ⟨h, h1, h2, h3⟩ := thm_class_trace_orders p K Ω D q cq sq hw n hn 1 (p ^ j)
  refine ⟨fun i => (h i).1, ?_⟩
  dsimp only
  let Y := unramifiedModule K Ω p q.ker
  let eY := QuotientAddGroup.quotientAddEquivOfEq
    (traceImage_one (K := K) (Ω := Ω) p (p ^ j) q.ker)
  have cY : Nat.card (traceCokernel p (p ^ j) q.ker (MulAut.conj (1 : Ω ≃ₐ[K] Ω)).toMonoidHom) =
      Nat.card (Y ⧸ multiples (p ^ j) ℤ Y) :=
    Nat.card_congr eY.toEquiv
  have fY : Finite (traceCokernel p (p ^ j) q.ker (MulAut.conj (1 : Ω ≃ₐ[K] Ω)).toMonoidHom) ↔
      Finite (Y ⧸ multiples (p ^ j) ℤ Y) :=
    eY.toEquiv.finite_iff
  have eB : ∀ i, Nat.card (axisClassCokernel q h 1 (p ^ j) i) =
      Nat.card (axisScalarQuotient q (fun i => (h i).1) (p ^ j) i) := by
    intro i
    let := (h i).1
    let := (h i).2
    let : NumberField (axisField q i) := NumberField.of_module_finite K _
    exact Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq
      (classTrace_range_one p (p ^ j) ((1 : Ω ≃ₐ[K] Ω).restrictNormal (axisField q i))
        ((AlgEquiv.restrictNormal_eq_one_iff _ _).mpr fun _ _ => rfl))).toEquiv
  simp only [eB, cY, fY] at h1 h2
  refine ⟨h1, h2, fun hz k hk => ?_⟩
  rw [← eB, ← eB]
  exact h3 (eY.toEquiv.infinite_iff.mpr hz) k hk

end P0074
