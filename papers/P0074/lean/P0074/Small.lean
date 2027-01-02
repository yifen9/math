module

public import P0074.Axis
public import B0193.Arithmetic.PrimaryClassNorm
public import B0193.Arithmetic.PrimaryClassOrder
public import B0193.Arithmetic.AxisSubmodules
public import B0193.Arithmetic.LatticeInertia
public import B0193.Arithmetic.AdjacentTraceCriterion
public import B0193.Algebra.KernelRank

public section

namespace P0074

open B0193 B0193.Statements NumberField

theorem primary_norm_unique {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] {f g : PrimaryClasses p L →* PrimaryClasses p K}
    (hf : IsPrimaryNorm f) (hg : IsPrimaryNorm g) : f = g :=
  (primary_class_norm p K L).1.unique hf hg

theorem axis_range_mono {p : ℕ} [Fact p.Prime] (D : Type) [CommGroup D] {n i : ℕ} (h : n ≤ i) :
    (axisHom p D i).range ≤ (axisHom p D n).range := by
  rintro _ ⟨x, rfl⟩
  refine ⟨.ofAdd ((p : PadicInt p) ^ (i - n) * x.toAdd), ?_⟩
  show ((Multiplicative.ofAdd ((p : PadicInt p) ^ n *
      ((p : PadicInt p) ^ (i - n) * Multiplicative.toAdd x)), (1 : D)) :
        Multiplicative (PadicInt p) × D) =
    (Multiplicative.ofAdd ((p : PadicInt p) ^ i * Multiplicative.toAdd x), 1)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

theorem axisRamification_mono {p : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D] [Field K]
    [Field Ω] [Algebra K Ω] (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) {n i : ℕ}
    (h : n ≤ i) (hn : axisRamification q n) : axisRamification q i :=
  fun P hP hne => (axis_range_mono D h).trans (hn P hP hne)

theorem axisRamification_of_admissible {p d : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D]
    [Field K] [Field Ω] [Algebra K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p))
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) (n : ℕ) (hk : π.ker ≤ q.ker)
    (hi : ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
      (P.inertia (Ω ≃ₐ[K] Ω)).map π ≠ ⊥ →
      (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q) :
    axisRamification q n := by
  intro P hP hne
  apply hi P hP
  intro hb
  apply hne
  rw [Subgroup.map_eq_bot_iff] at hb ⊢
  exact hb.trans hk

theorem p_le_jacobson (p : ℕ) [Fact p.Prime] :
    Ideal.span {((p : ℕ) : Series p 1)} ≤ Ring.jacobson (Series p 1) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    map_natCast]
  exact PadicInt.p_nonunit

theorem step_order {p : ℕ} [hp : Fact p.Prime] {D K Ω : Type} [CommGroup D] [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D)
    (dim : ∀ i, FiniteDimensional K (axisField q i)) (i B : ℕ)
    (hE : ElementaryAxisNorm q i B) :
    axisClassOrder q dim (i + 1) ≤ p ^ B * axisClassOrder q dim i := by
  obtain ⟨h, f1, f2, f, ⟨-, -, -, htB, he⟩, -⟩ := hE
  let : NumberField (axisField q i) := NumberField.of_module_finite K _
  let : NumberField (axisField q (i + 1)) := NumberField.of_module_finite K _
  have o1 : axisClassOrder q dim i = p ^ (classNumber (axisField q i)).factorization p :=
    primary_class_order p (axisField q i)
  have o2 : axisClassOrder q dim (i + 1) =
      p ^ (classNumber (axisField q (i + 1))).factorization p :=
    primary_class_order p (axisField q (i + 1))
  have he' : (classNumber (axisField q i)).factorization p +
      quotientRank p (⊥ : Submodule ℤ (Additive f.ker)) =
        (classNumber (axisField q (i + 1))).factorization p := he
  rw [o1, o2, ← he', pow_add, mul_comm (p ^ B)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos htB)

theorem cor_zero_step : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∀ n : ℕ, axisRamification q n →
    let Y := unramifiedModule K Ω p q.ker
    let E := axisField q n
    let L := axisField q (n + 1)
    let J := fun i => layerKernel p q.ker (axisSubgroup q i)
    ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ∀ f : PrimaryClasses p L →* PrimaryClasses p E, IsPrimaryNorm f →
        let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
        let g := (classNumber L).factorization p - (classNumber E).factorization p
        (g = 0 ↔ t = 0) ∧
        (t < (p - 1) * p ^ n → ∃ dim : ∀ i, FiniteDimensional K (axisField q i),
          ∀ k, (∀ y, y ∈ J (n + k) ↔ ∃ x ∈ J n, p ^ k • x = y) ∧
            axisClassOrder q dim (n + k) ≤ p ^ (k * t) * axisClassOrder q dim n) ∧
        (t = 0 → J n = ⊥ ∧ ∃ dim : ∀ i, FiniteDimensional K (axisField q i),
          ∀ i ≥ n, axisClassOrder q dim i = Nat.card Y) := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw n hn Y E L J
  obtain ⟨h, f1, f2, hex⟩ := thm_small_norm_kernels p K Ω D q cq sq hw n hn
  refine ⟨h, f1, f2, ?_⟩
  intro f hf t g
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨f0, ⟨hp0, -, hiff, himp⟩, -⟩ := hex
  have e : f = f0 := primary_norm_unique hf hp0
  subst e
  have : g = (classNumber L).factorization p - (classNumber E).factorization p := rfl
  have hiff' : t < (p - 1) * p ^ n ↔ g < (p - 1) * p ^ n := hiff
  have : 0 < (p - 1) * p ^ n :=
    Nat.mul_pos (by have := hp.out.two_le; omega) (pow_pos hp.out.pos n)
  have hstep : t < (p - 1) * p ^ n →
      (classNumber E).factorization p + t = (classNumber L).factorization p :=
    fun ht => (himp ht).2.1
  have hiter : t < (p - 1) * p ^ n → ∀ k y, y ∈ J (n + k) ↔ ∃ x ∈ J n, p ^ k • x = y := by
    intro ht k
    obtain ⟨-, -, -, dim, hdim⟩ := himp ht
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      have s := (hdim (n + k) (by omega)).1 y
      change y ∈ J (n + k + 1) ↔ _
      refine s.trans ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, rfl⟩ := (ih x).mp hx
        exact ⟨z, hz, by rw [pow_succ', mul_smul]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨p ^ k • z, (ih _).mpr ⟨z, hz, rfl⟩, by rw [pow_succ', mul_smul]⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hg0
      have ht : t < (p - 1) * p ^ n := hiff'.mpr (by omega)
      have := hstep ht
      omega
    · intro ht0
      have := hstep (by omega)
      omega
  · intro ht
    obtain ⟨-, -, -, dim, hdim⟩ := himp ht
    refine ⟨dim, fun k => ⟨hiter ht k, ?_⟩⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have s := step_order q dim (n + k) t (hdim (n + k) (by omega)).2.1
      calc axisClassOrder q dim (n + (k + 1)) = axisClassOrder q dim (n + k + 1) := rfl
        _ ≤ p ^ t * axisClassOrder q dim (n + k) := s
        _ ≤ p ^ t * (p ^ (k * t) * axisClassOrder q dim n) := Nat.mul_le_mul_left _ ih
        _ = p ^ ((k + 1) * t) * axisClassOrder q dim n := by ring
  · intro ht0
    have ht : t < (p - 1) * p ^ n := by omega
    obtain ⟨⟨ek⟩, -, -, -⟩ := himp ht
    have kill : ∀ a : Additive f.ker, p • a = 0 := by
      intro a
      obtain ⟨x, rfl⟩ := ek.surjective a
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_nsmul, ← map_nsmul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr ((mem_multiples_iff p _).mpr ⟨y, rfl⟩), map_zero]
    have card1 : Nat.card (Additive f.ker) = 1 := by
      have c := (rank_le_card p (Additive f.ker)).2.mpr kill
      have c' : p ^ t = Nat.card (Additive f.ker) := c
      rw [← c', ht0, pow_zero]
    have : Subsingleton (Additive f.ker) := (Nat.card_eq_one_iff_unique.mp card1).1
    have hJp : ∀ x ∈ J n, ∃ z ∈ J n, p • z = x := by
      intro x hx
      have h0 : ek (Submodule.Quotient.mk ⟨x, hx⟩) = ek 0 := Subsingleton.elim _ _
      obtain ⟨z, hz⟩ := (mem_multiples_iff p _).mp
        ((Submodule.Quotient.mk_eq_zero _).mp (ek.injective h0))
      exact ⟨z.val, z.property, congrArg Subtype.val hz⟩
    obtain ⟨_, -, _, -, dimA, J', hJ'⟩ := axis_submodules p K Ω D q cq sq hw
    have memJ : ∀ i x, x ∈ J' i ↔ x ∈ J i := by
      intro i x
      change x ∈ (J' i).toAddSubgroup ↔ _
      rw [(hJ' i).1]
    have hle : J' n ≤ Ideal.span {((p : ℕ) : Series p 1)} • J' n := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := hJp x ((memJ n x).mp hx)
      rw [← Nat.cast_smul_eq_nsmul (Series p 1)]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ((memJ n z).mpr hz)
    have hbot : J' n = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ (IsNoetherian.noetherian (J' n)) hle
        (p_le_jacobson p)
    have hJn : J n = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      have := (memJ n x).mpr hx
      rw [hbot, Submodule.mem_bot] at this
      rw [this]
      exact AddSubgroup.zero_mem _
    refine ⟨hJn, dimA, fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hk : J' (n + k) = ⊥ := by
      refine eq_bot_iff.mpr fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := (hiter ht k y).mp ((memJ (n + k) y).mp hy)
      rw [hJn, AddSubgroup.mem_bot] at hx
      rw [hx, smul_zero]
      exact Submodule.zero_mem _
    rw [← ((hJ' (n + k)).2.2 (axisRamification_mono q (by omega) hn)).2]
    exact Nat.card_congr ((J' (n + k)).quotEquivOfEqBot hk).toEquiv

end P0074
