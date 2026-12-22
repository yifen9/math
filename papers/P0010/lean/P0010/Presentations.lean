module

public import P0010.Consequences
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace P0010

universe u

noncomputable section

open Multiplicative

theorem hom_ext_multiplicative_prod {G : Type*} [Group G] {f g : Multiplicative (ℤ × ℤ) →* G}
    (h₁ : f (ofAdd (1, 0)) = g (ofAdd (1, 0))) (h₂ : f (ofAdd (0, 1)) = g (ofAdd (0, 1))) :
    f = g := by
  refine MonoidHom.ext fun p => ?_
  have hp : p = ofAdd (1, 0) ^ (toAdd p).1 * ofAdd (0, 1) ^ (toAdd p).2 :=
    toAdd.injective (by simp)
  rw [hp, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h₁, h₂]

def commutePairHom {G : Type*} [Group G] {x y : G} (h : Commute x y) :
    Multiplicative (ℤ × ℤ) →* G :=
  ((zpowersHom G x).noncommCoprod (zpowersHom G y) fun _ _ => h.zpow_zpow _ _).comp
    (MulEquiv.prodMultiplicative ℤ ℤ).toMonoidHom

theorem commutePairHom_apply {G : Type*} [Group G] {x y : G} (h : Commute x y)
    (p : Multiplicative (ℤ × ℤ)) : commutePairHom h p = x ^ (toAdd p).1 * y ^ (toAdd p).2 :=
  rfl

def presentedGroupCommutatorRelatorEquiv :
    PresentedGroup ({commutatorRelator} : Set (FreeGroup (Fin 2))) ≃* Multiplicative (ℤ × ℤ) :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := ![ofAdd (1, 0), ofAdd (0, 1)]) fun _ hr => by
      rw [Set.mem_singleton_iff.1 hr]
      exact lift_commutatorRelator_eq_one (mul_comm _ _))
    (commutePairHom (x := PresentedGroup.of 0) (y := PresentedGroup.of 1) (by
      have : PresentedGroup.mk ({commutatorRelator} : Set (FreeGroup (Fin 2)))
          (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = 1 :=
        PresentedGroup.one_of_mem (Set.mem_singleton_iff.2 rfl)
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at this
      exact commutatorElement_eq_one_iff_mul_comm.1 ((commutatorElement_def _ _).trans this)))
    (PresentedGroup.ext fun i => by
      fin_cases i <;> simp [commutePairHom_apply])
    (hom_ext_multiplicative_prod (by simp [commutePairHom_apply]) (by simp [commutePairHom_apply]))

theorem presentedGroupCommutatorRelatorEquiv_of (i : Fin 2) :
    presentedGroupCommutatorRelatorEquiv (PresentedGroup.of i) =
      ![ofAdd (1, 0), ofAdd (0, 1)] i := by
  simp [presentedGroupCommutatorRelatorEquiv]

variable (K : Type u) [Field K]

abbrev PresentedAlgebra {d : ℕ} (R : Set (FreeAlgebra K (Fin d))) :=
  RingQuot fun a b : FreeAlgebra K (Fin d) => a ∈ R ∧ b = 0

abbrev PresentedAlgebra.mk {d : ℕ} (R : Set (FreeAlgebra K (Fin d))) :
    FreeAlgebra K (Fin d) →ₐ[K] PresentedAlgebra K R :=
  RingQuot.mkAlgHom K _

theorem PresentedAlgebra.mk_eq_zero {d : ℕ} {R : Set (FreeAlgebra K (Fin d))}
    {r : FreeAlgebra K (Fin d)} (hr : r ∈ R) : PresentedAlgebra.mk K R r = 0 :=
  (RingQuot.mkAlgHom_rel K (s := fun a b : FreeAlgebra K (Fin d) => a ∈ R ∧ b = 0)
    ⟨hr, rfl⟩).trans (map_zero _)

theorem commute_of_forall_commute_ι {X A : Type*} [Semiring A] [Algebra K A]
    (f : FreeAlgebra K X →ₐ[K] A)
    (h : ∀ i j, Commute (f (FreeAlgebra.ι K i)) (f (FreeAlgebra.ι K j)))
    (a b : FreeAlgebra K X) : Commute (f a) (f b) := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes _ _
  | grade1 i =>
    induction b using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes]
      exact (Algebra.commutes _ _).symm
    | grade1 j => exact h i j
    | mul _ _ h₁ h₂ =>
      rw [map_mul]
      exact h₁.mul_right h₂
    | add _ _ h₁ h₂ =>
      rw [map_add]
      exact h₁.add_right h₂
  | mul _ _ h₁ h₂ =>
    rw [map_mul]
    exact h₁.mul_left h₂
  | add _ _ h₁ h₂ =>
    rw [map_add]
    exact h₁.add_left h₂

def presentedAlgebraCommutatorRelationEquiv :
    PresentedAlgebra K {commutatorRelation K} ≃ₐ[K] MvPolynomial (Fin 2) K :=
  letI : CommRing (PresentedAlgebra K {commutatorRelation K}) :=
    { (inferInstance : Ring (PresentedAlgebra K {commutatorRelation K})) with
      mul_comm := by
        have h := PresentedAlgebra.mk_eq_zero K (Set.mem_singleton (commutatorRelation K))
        rw [commutatorRelation, map_sub, map_mul, map_mul, sub_eq_zero] at h
        intro a b
        obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K _ a
        obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective K _ b
        refine (commute_of_forall_commute_ι K (PresentedAlgebra.mk K _) (fun i j => ?_) a b).eq
        fin_cases i <;> fin_cases j
        exacts [Commute.refl _, h, h.symm, Commute.refl _] }
  AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K MvPolynomial.X, fun _ _ ⟨ha, hb⟩ => by
      rw [Set.mem_singleton_iff.1 ha, hb]
      simp [commutatorRelation, mul_comm]⟩)
    (MvPolynomial.aeval fun i => PresentedAlgebra.mk K _ (FreeAlgebra.ι K i))
    (by ext; simp) (by ext; simp)

theorem presentedAlgebraCommutatorRelationEquiv_mk_ι (i : Fin 2) :
    presentedAlgebraCommutatorRelationEquiv K (PresentedAlgebra.mk K _ (FreeAlgebra.ι K i)) =
      MvPolynomial.X i := by
  simp [presentedAlgebraCommutatorRelationEquiv]

def presentedAlgebraLaurentRelationsEquiv :
    PresentedAlgebra K (laurentRelations K : Set (FreeAlgebra K (Fin 4))) ≃ₐ[K]
      MonoidAlgebra K (Multiplicative (ℤ × ℤ)) := by
  let q := PresentedAlgebra.mk K (laurentRelations K : Set (FreeAlgebra K (Fin 4)))
  let x i := q (FreeAlgebra.ι K i)
  have hrel : x 0 * x 1 = 1 ∧ x 1 * x 0 = 1 ∧ x 2 * x 3 = 1 ∧ x 3 * x 2 = 1 ∧
      x 0 * x 2 = x 2 * x 0 := by
    have h : ∀ r ∈ laurentRelations K, q r = 0 := fun r hr =>
      PresentedAlgebra.mk_eq_zero K (Finset.mem_coe.2 hr)
    have h₁ := h (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - 1) (by simp [laurentRelations])
    have h₂ := h (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0 - 1) (by simp [laurentRelations])
    have h₃ := h (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 3 - 1) (by simp [laurentRelations])
    have h₄ := h (FreeAlgebra.ι K 3 * FreeAlgebra.ι K 2 - 1) (by simp [laurentRelations])
    have h₅ := h (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 2 - FreeAlgebra.ι K 2 * FreeAlgebra.ι K 0)
      (by simp [laurentRelations])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h₁ h₂ h₃ h₄
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  let u : (PresentedAlgebra K (laurentRelations K : Set (FreeAlgebra K (Fin 4))))ˣ :=
    ⟨x 0, x 1, hrel.1, hrel.2.1⟩
  let v : (PresentedAlgebra K (laurentRelations K : Set (FreeAlgebra K (Fin 4))))ˣ :=
    ⟨x 2, x 3, hrel.2.2.1, hrel.2.2.2.1⟩
  let φ := commutePairHom (show Commute u v from Units.ext hrel.2.2.2.2)
  let F : Fin 4 → MonoidAlgebra K (Multiplicative (ℤ × ℤ)) := MonoidAlgebra.of K _ ∘
    ![ofAdd (1, 0), (ofAdd (1, 0))⁻¹, ofAdd (0, 1), (ofAdd (0, 1))⁻¹]
  have hF : ∀ r ∈ laurentRelations K, FreeAlgebra.lift K F r = 0 := by
    have e : ∀ p : Multiplicative (ℤ × ℤ), MonoidAlgebra.of K _ p * MonoidAlgebra.of K _ p⁻¹ = 1 ∧
        MonoidAlgebra.of K _ p⁻¹ * MonoidAlgebra.of K _ p = 1 := fun p =>
      ⟨by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
    simp only [laurentRelations, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, map_sub, map_mul, map_one, FreeAlgebra.lift_ι_apply, sub_eq_zero]
    exact ⟨(e _).1, (e _).2, (e _).1, (e _).2, mul_comm _ _⟩
  let f : PresentedAlgebra K (laurentRelations K : Set (FreeAlgebra K (Fin 4))) →ₐ[K]
      MonoidAlgebra K (Multiplicative (ℤ × ℤ)) :=
    RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K F, fun r _ ⟨hr, h0⟩ => by
      rw [h0, map_zero]
      exact hF r hr⟩
  let g := MonoidAlgebra.lift K _ _ ((Units.coeHom _).comp φ)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · have key : (Units.map (f : PresentedAlgebra K (laurentRelations K : Set (FreeAlgebra K (Fin 4)))
        →* MonoidAlgebra K (Multiplicative (ℤ × ℤ)))).comp φ = (MonoidAlgebra.of K _).toHomUnits :=
      hom_ext_multiplicative_prod (Units.ext (by simp [f, φ, commutePairHom_apply, u, x, q, F]))
        (Units.ext (by simp [f, φ, commutePairHom_apply, v, x, q, F]))
    refine MonoidAlgebra.algHom_ext (fun p => ?_) (Subsingleton.elim _ _)
    simpa [g] using congrArg Units.val (DFunLike.congr_fun key p)
  · ext i
    fin_cases i <;> simp [f, g, φ, commutePairHom_apply, u, v, x, q, F]

theorem presentedAlgebraLaurentRelationsEquiv_mk_ι (i : Fin 4) :
    presentedAlgebraLaurentRelationsEquiv K (PresentedAlgebra.mk K _ (FreeAlgebra.ι K i)) =
      MonoidAlgebra.of K _
        (![ofAdd (1, 0), (ofAdd (1, 0))⁻¹, ofAdd (0, 1), (ofAdd (0, 1))⁻¹] i) := by
  simp [presentedAlgebraLaurentRelationsEquiv]

section

attribute [local instance] LieRing.ofAssociativeRing

def lieQuotientLieBracketRelationEquiv :
    (FreeLieAlgebra K (Fin 2) ⧸
      LieSubmodule.lieSpan K (FreeLieAlgebra K (Fin 2)) {lieBracketRelation K}) ≃ₗ⁅K⁆
      (Fin 2 → K) := by
  let I := LieSubmodule.lieSpan K (FreeLieAlgebra K (Fin 2)) {lieBracketRelation K}
  let F := FreeLieAlgebra.lift K fun i : Fin 2 => (Pi.single i 1 : Fin 2 → K)
  have hz : ∀ a b : Fin 2 → K, ⁅a, b⁆ = 0 := fun a b => by rw [Ring.lie_def, mul_comm, sub_self]
  have hr : lieBracketRelation K ∈ F.ker := by
    rw [LieHom.mem_ker, lieBracketRelation, LieHom.map_lie, hz]
  have hI : I.toSubmodule ≤ LinearMap.ker (F : FreeLieAlgebra K (Fin 2) →ₗ[K] Fin 2 → K) :=
    fun a ha => LinearMap.mem_ker.2
      (LieHom.mem_ker.1 (LieSubmodule.lieSpan_le.2 (Set.singleton_subset_iff.2 hr) ha))
  have h :
      ⁅LieIdeal.mkQ I (FreeLieAlgebra.of K 0), LieIdeal.mkQ I (FreeLieAlgebra.of K 1)⁆ = 0 := by
    rw [← LieHom.map_lie]
    exact (LieIdeal.mkQ_eq_zero I).2 (LieSubmodule.subset_lieSpan (Set.mem_singleton _))
  have h' :
      ⁅LieIdeal.mkQ I (FreeLieAlgebra.of K 1), LieIdeal.mkQ I (FreeLieAlgebra.of K 0)⁆ = 0 := by
    rw [← lie_skew, h, neg_zero]
  let f : (FreeLieAlgebra K (Fin 2) ⧸ I) →ₗ⁅K⁆ (Fin 2 → K) :=
    { I.toSubmodule.liftQ (F : FreeLieAlgebra K (Fin 2) →ₗ[K] Fin 2 → K) hI with
      map_lie' := by
        rintro ⟨a⟩ ⟨b⟩
        rw [hz]
        exact (F.map_lie a b).trans (hz _ _) }
  let g : (Fin 2 → K) →ₗ⁅K⁆ (FreeLieAlgebra K (Fin 2) ⧸ I) :=
    { Fintype.linearCombination K fun i => LieIdeal.mkQ I (FreeLieAlgebra.of K i) with
      map_lie' := by
        intro v w
        simp only [LieIdeal.mkQ_apply] at h h'
        simp [hz, Fintype.linearCombination_apply, Fin.sum_univ_two, h, h'] }
  have hf : ∀ i, f (LieIdeal.mkQ I (FreeLieAlgebra.of K i)) = Pi.single i 1 := fun i =>
    FreeLieAlgebra.lift_of_apply (R := K) (fun j : Fin 2 => (Pi.single j 1 : Fin 2 → K)) i
  refine { f with invFun := g, left_inv := fun a => ?_, right_inv := fun v => ?_ }
  · obtain ⟨a, rfl⟩ := LieIdeal.surjective_mkQ I a
    refine LieHom.congr_fun (f := (g.comp f).comp (LieIdeal.mkQ I)) (g := LieIdeal.mkQ I)
      (FreeLieAlgebra.hom_ext fun i => ?_) a
    show Fintype.linearCombination K (fun j => LieIdeal.mkQ I (FreeLieAlgebra.of K j))
      (f (LieIdeal.mkQ I (FreeLieAlgebra.of K i))) = _
    rw [hf, Fintype.linearCombination_apply_single, one_smul]
  · show f (∑ i, v i • LieIdeal.mkQ I (FreeLieAlgebra.of K i)) = v
    simp only [LieIdeal.mkQ_apply] at hf
    ext j
    fin_cases j <;> simp [hf, Fin.sum_univ_two]

theorem lieQuotientLieBracketRelationEquiv_mkQ_of (i : Fin 2) :
    lieQuotientLieBracketRelationEquiv K (LieIdeal.mkQ _ (FreeLieAlgebra.of K i)) =
      Pi.single i 1 :=
  FreeLieAlgebra.lift_of_apply (R := K) (fun j : Fin 2 => (Pi.single j 1 : Fin 2 → K)) i

end

end

end P0010
