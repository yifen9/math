module

public import P0034.Theorems

public section

namespace P0034

universe u

open B0081 Polynomial Finset MulAction

open scoped Classical

section Transfer

variable {G H : Type u} [Group G] [Group H] (φ : G ≃* H)

theorem marks_eq_comap {X : Type*} [MulAction G X] [MulAction H X]
    (hX : ∀ (h : H) (x : X), h • x = φ.symm h • x) (K : Subgroup H) :
    marks H X K = marks G X (K.comap φ.toMonoidHom) := by
  simp only [marks]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [mem_fixedPoints_subgroup, mem_fixedPoints_subgroup]
  constructor
  · intro h g hg
    have := h (φ g) hg
    rwa [hX, MulEquiv.symm_apply_apply] at this
  · intro h g hg
    rw [hX]
    refine h _ ?_
    show φ (φ.symm g) ∈ K
    rwa [MulEquiv.apply_symm_apply]

def transferHom : burnsideRing G →+* burnsideRing H where
  toFun f := ⟨fun K ↦ (f : Subgroup G → ℤ) (K.comap φ.toMonoidHom), by
    obtain ⟨X, Y, _, _, _, _, h⟩ := f.2
    let := MulAction.compHom X φ.symm.toMonoidHom
    let := MulAction.compHom Y φ.symm.toMonoidHom
    refine ⟨X, Y, inferInstance, inferInstance, inferInstance, inferInstance, funext fun K ↦ ?_⟩
    simp only [h, Pi.sub_apply, marks_eq_comap φ (X := X) (fun _ _ ↦ rfl),
      marks_eq_comap φ (X := Y) (fun _ _ ↦ rfl)]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem transferHom_burnsideClass (X : Type u) [Finite X] [MulAction G X] [MulAction H X]
    (hX : ∀ (h : H) (x : X), h • x = φ.symm h • x) :
    transferHom φ (burnsideClass G X) = burnsideClass H X :=
  Subtype.ext (funext fun K ↦ (marks_eq_comap φ hX K).symm)

theorem isomorphicPermutationModules_transfer {R : Type*} [CommRing R] {X Y : Type*}
    [MulAction G X] [MulAction H X] [MulAction G Y] [MulAction H Y]
    (hX : ∀ (h : H) (x : X), h • x = φ.symm h • x) (hY : ∀ (h : H) (y : Y), h • y = φ.symm h • y)
    (h : IsomorphicPermutationModules R G X Y) : IsomorphicPermutationModules R H X Y := by
  obtain ⟨E, hE⟩ := isomorphicPermutationModules_iff.mp h
  refine isomorphicPermutationModules_iff.mpr ⟨E, fun g ↦ ?_⟩
  have e1 : (g • · : X → X) = (φ.symm g • ·) := funext (hX g)
  have e2 : (g • · : Y → Y) = (φ.symm g • ·) := funext (hY g)
  rw [e1, e2]
  exact hE (φ.symm g)

variable [Fintype G] [Fintype H] {S : Type u} [MulAction G S] [MulAction H S] [Fintype S]
  (hS : ∀ (h : H) (s : S), h • s = φ.symm h • s)

include hS

omit [Fintype G] [Fintype H] in
theorem transferHom_symmetricPowerClass (m : ℕ) :
    transferHom φ (symmetricPowerClass G S m) = symmetricPowerClass H S m := by
  refine transferHom_burnsideClass φ _ fun h d ↦ Subtype.ext (Finsupp.ext fun s ↦ ?_)
  rw [smul_monomialsOfDegree_apply, smul_monomialsOfDegree_apply, hS, map_inv]

theorem transferHom_orbitCoefficient (m : ℕ) :
    transferHom φ (orbitCoefficient G S m) = orbitCoefficient H S m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases eq_or_ne m 0 with rfl | hm
  · rw [orbitCoefficient_zero, orbitCoefficient_zero, map_one]
  rw [orbitCoefficient_eq hm, orbitCoefficient_eq hm, map_neg, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [map_mul, ih i (Finset.mem_range.mp hi), transferHom_symmetricPowerClass φ hS]

theorem map_transferHom_orbitClass :
    (orbitClass (⊤ : Subgroup G) (∅ : Finset S)).map (transferHom φ) =
      orbitClass (⊤ : Subgroup H) (∅ : Finset S) := by
  ext j
  rw [coeff_map]
  rcases le_or_gt j (Fintype.card S) with hj | hj
  · rw [coeff_orbitClass hj, coeff_orbitClass hj, transferHom_orbitCoefficient φ hS]
  · rw [coeff_orbitClass_eq_zero hj, coeff_orbitClass_eq_zero hj, map_zero]

end Transfer

section Relations

variable (G : Type u) [Group G]

def uniformRelations : Ideal (burnsideRing G)[X] where
  carrier := {p | ∀ (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D]
    [IsGalois k D] (φ : G ≃* (D ≃ₐ[k] D)), realizationEval k D (p.map (transferHom φ)) = 0}
  add_mem' {p q} hp hq k D _ _ _ _ _ φ := by
    rw [Polynomial.map_add, map_add, hp k D φ, hq k D φ, add_zero]
  zero_mem' k D _ _ _ _ _ φ := by
    rw [Polynomial.map_zero, map_zero]
  smul_mem' c p hp k D _ _ _ _ _ φ := by
    rw [smul_eq_mul, Polynomial.map_mul, map_mul, hp k D φ, mul_zero]

variable {G}

theorem mem_uniformRelations {p : (burnsideRing G)[X]} :
    p ∈ uniformRelations G ↔ ∀ (k D : Type u) [Field k] [Field D] [Algebra k D]
      [FiniteDimensional k D] [IsGalois k D] (φ : G ≃* (D ≃ₐ[k] D)),
        realizationEval k D (p.map (transferHom φ)) = 0 :=
  Iff.rfl

theorem orbitClass_sub_mem_uniformRelations [Fintype G] {S T : Type u} [MulAction G S]
    [MulAction G T] [Fintype S] [Fintype T] (h : IsomorphicPermutationModules ℤ G S T) :
    orbitClass (⊤ : Subgroup G) (∅ : Finset T) - orbitClass (⊤ : Subgroup G) (∅ : Finset S) ∈
      uniformRelations G := by
  refine mem_uniformRelations.mpr fun k D _ _ _ _ _ φ ↦ ?_
  let := MulAction.compHom S φ.symm.toMonoidHom
  let := MulAction.compHom T φ.symm.toMonoidHom
  let : Fintype (D ≃ₐ[k] D) := Fintype.ofFinite _
  have hS : ∀ (g : D ≃ₐ[k] D) (x : S), g • x = φ.symm g • x := fun _ _ ↦ rfl
  have hT : ∀ (g : D ≃ₐ[k] D) (x : T), g • x = φ.symm g • x := fun _ _ ↦ rfl
  rw [Polynomial.map_sub, map_transferHom_orbitClass φ hS, map_transferHom_orbitClass φ hT,
    map_sub, realizationEval_orbitClass_eq (isomorphicPermutationModules_transfer φ hT hS h.symm),
    sub_self]

end Relations

section Monic

theorem map_aeval_int {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : A)
    (p : ℤ[X]) : f (aeval x p) = aeval (f x) p :=
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x p).symm

theorem map_aeval_mul_eq_zero {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {x v : A}
    {p : ℤ[X]} (h : aeval x p * v = 0) : aeval (f x) p * f v = 0 := by
  rw [← map_aeval_int, ← map_mul, h, map_zero]

variable (G : Type u) [Group G] [Finite G]

theorem exists_monic_uniform :
    ∃ Δ : ℤ[X], Δ.Monic ∧ ∀ (k D : Type u) [Field k] [Field D] [Algebra k D]
      [FiniteDimensional k D] [IsGalois k D] (φ : G ≃* (D ≃ₐ[k] D)),
      ∀ y ∈ integralDifferences G,
        aeval (lefschetzClass k) Δ * realization k D (transferHom φ y) = 0 := by
  let := Fintype.ofFinite G
  set ψ := Ideal.Quotient.mk (uniformRelations G) with hψdef
  have hψ : ∀ q : (burnsideRing G)[X], ψ q = q.eval₂ (ψ.comp C) (ψ X) := fun q ↦ by
    rw [← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
  let P : Submodule ℤ ((burnsideRing G)[X] ⧸ uniformRelations G) :=
    ((integralDifferences G).restrictScalars ℤ).map (ψ.comp C).toAddMonoidHom.toIntLinearMap
  have hP : P.FG := (IsNoetherian.noetherian _).map _
  have key : ∀ (S T : Type u) [MulAction G S] [MulAction G T] [Fintype S] [Fintype T],
      IsomorphicPermutationModules ℤ G S T →
      ψ X ^ (Fintype.card S - 1) * ψ (C (burnsideClass G S - burnsideClass G T)) ∈
        Submodule.span ℤ {x | ∃ w ∈ P, ∃ j < Fintype.card S - 1, x = ψ X ^ j * w} := by
    intro S T _ _ _ _ h
    set N := Fintype.card S with hN
    have hNT : Fintype.card T = N := (card_eq_of_isomorphicPermutationModules h).symm
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · have : IsEmpty S := Fintype.card_eq_zero_iff.mp h0
      have : IsEmpty T := Fintype.card_eq_zero_iff.mp (hNT.trans h0)
      rw [burnsideClass_empty, burnsideClass_empty, sub_self, map_zero, map_zero, mul_zero]
      exact zero_mem _
    set p := orbitClass (⊤ : Subgroup G) (∅ : Finset T) -
      orbitClass (⊤ : Subgroup G) (∅ : Finset S) with hp
    have hcoeff : ∀ j < N,
        p.coeff j = orbitCoefficient G T (N - j) - orbitCoefficient G S (N - j) := fun j hj ↦ by
      rw [hp, coeff_sub, coeff_orbitClass hj.le, coeff_orbitClass (hNT ▸ hj.le), hNT]
    have hdeg : p.natDegree < N := by
      rw [Nat.lt_iff_le_pred hpos, natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hj' : N - 1 < j := by simpa [Nat.pred_eq_sub_one] using hj
      rcases Nat.lt_or_ge N j with hNj | hNj
      · have hT : Fintype.card T < j := by rw [hNT]; exact hNj
        have hS : Fintype.card S < j := by rw [← hN]; exact hNj
        rw [hp, coeff_sub, coeff_orbitClass_eq_zero hT, coeff_orbitClass_eq_zero hS, sub_zero]
      · have hjN : j = N := by omega
        have hT : j ≤ Fintype.card T := by rw [hNT]; omega
        have hS : j ≤ Fintype.card S := by rw [← hN]; omega
        rw [hp, coeff_sub, coeff_orbitClass hT, coeff_orbitClass hS, hNT, ← hN, hjN, Nat.sub_self,
          orbitCoefficient_zero, orbitCoefficient_zero, sub_self]
    have hτ : ψ p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (orbitClass_sub_mem_uniformRelations h)
    rw [hψ, eval₂_eq_sum_range' _ hdeg, show N = N - 1 + 1 by omega, sum_range_succ] at hτ
    have htop : p.coeff (N - 1) = burnsideClass G S - burnsideClass G T := by
      rw [hcoeff _ (by omega), show N - (N - 1) = 1 by omega, orbitCoefficient_one,
        orbitCoefficient_one]
      ring
    rw [htop] at hτ
    simp only [RingHom.comp_apply] at hτ
    have hrw : ψ X ^ (N - 1) * ψ (C (burnsideClass G S - burnsideClass G T)) =
        -∑ j ∈ range (N - 1), ψ (C (p.coeff j)) * ψ X ^ j := by
      linear_combination hτ
    rw [hrw]
    refine neg_mem (sum_mem fun j hj ↦ Submodule.subset_span ⟨ψ (C (p.coeff j)),
      ⟨p.coeff j, ?_, rfl⟩, j, mem_range.mp hj, mul_comm (ψ (C (p.coeff j))) (ψ X ^ j)⟩)
    rw [hcoeff j (by have := mem_range.mp hj; omega)]
    exact orbitCoefficient_sub_mem h.symm _
  obtain ⟨Δ, hΔ, hv⟩ := exists_monic_of_forall_mem_span (ψ X) P hP fun v hv ↦ by
    obtain ⟨y, ⟨S, T, _, _, _, _, h, rfl⟩, rfl⟩ := hv
    exact ⟨_, key S T h⟩
  refine ⟨Δ, hΔ, fun k D _ _ _ _ _ φ y hy ↦ ?_⟩
  let Ψ : (burnsideRing G)[X] ⧸ uniformRelations G →+* GrothendieckRing k :=
    Ideal.Quotient.lift (uniformRelations G)
      ((realizationEval k D).comp (mapRingHom (transferHom φ)))
      (fun p hp ↦ mem_uniformRelations.mp hp k D φ)
  have hX : Ψ (ψ X) = lefschetzClass k := by
    simp only [Ψ, hψdef, Ideal.Quotient.lift_mk, RingHom.comp_apply, coe_mapRingHom,
      Polynomial.map_X, realizationEval, coe_eval₂RingHom, eval₂_X]
  have hC : Ψ (ψ (C y)) = realization k D (transferHom φ y) := by
    simp only [Ψ, hψdef, Ideal.Quotient.lift_mk, RingHom.comp_apply, coe_mapRingHom,
      Polynomial.map_C, realizationEval, coe_eval₂RingHom, eval₂_C]
  have h1 := map_aeval_mul_eq_zero Ψ (hv (ψ (C y)) ⟨y, hy, rfl⟩)
  rw [hX, hC] at h1
  exact h1

theorem cor_uniform_group :
    ∃ Δ : ℤ[X], Δ.Monic ∧ ∀ (k D : Type u) [Field k] [Field D] [Algebra k D]
      [FiniteDimensional k D] [IsGalois k D] (φ : G ≃* (D ≃ₐ[k] D)) (S T : Type u)
      [MulAction G S] [MulAction G T] [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T]
      [Finite S] [Finite T], (∀ (g : D ≃ₐ[k] D) (s : S), g • s = φ.symm g • s) →
      (∀ (g : D ≃ₐ[k] D) (t : T), g • t = φ.symm g • t) →
      IsomorphicPermutationModules ℤ G S T →
      aeval (lefschetzClass k) Δ *
          (varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)) = 0 ∧
        ∀ d, algebraMap _ (LocalizedGrothendieckRing k)
          (varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)) ∈
            dimensionFiltration k d := by
  obtain ⟨Δ, hΔ, hv⟩ := exists_monic_uniform G
  refine ⟨Δ, hΔ, fun k D _ _ _ _ _ φ S T _ _ _ _ _ _ hS hT h ↦ ?_⟩
  have h1 := hv k D φ _ (sub_mem_integralDifferences G h)
  rw [map_sub, transferHom_burnsideClass φ S hS, transferHom_burnsideClass φ T hT,
    realization_sub] at h1
  refine ⟨h1, mem_dimensionFiltration_of_monic ?_ hΔ h1⟩
  exact sub_mem (specClass_mem_zeroDimensionalClasses _) (specClass_mem_zeroDimensionalClasses _)

end Monic

def orderCarrier (n : ℕ) : Type u := ULift.{u} (Fin n)

instance (n : ℕ) : Finite (orderCarrier.{u} n) :=
  inferInstanceAs (Finite (ULift.{u} (Fin n)))

theorem cor_uniform_card (n : ℕ) :
    ∃ Δ : ℤ[X], Δ.Monic ∧ ∀ (G : Type u) [Group G], Nat.card G = n →
      ∀ (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D] [IsGalois k D]
        (φ : G ≃* (D ≃ₐ[k] D)) (S T : Type u) [MulAction G S] [MulAction G T]
        [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T] [Finite S] [Finite T],
        (∀ (g : D ≃ₐ[k] D) (s : S), g • s = φ.symm g • s) →
        (∀ (g : D ≃ₐ[k] D) (t : T), g • t = φ.symm g • t) →
        IsomorphicPermutationModules ℤ G S T →
        aeval (lefschetzClass k) Δ * (varietyClass (finiteEtaleScheme k D S) -
          varietyClass (finiteEtaleScheme k D T)) = 0 := by
  have : Finite (Group (orderCarrier.{u} n)) :=
    Finite.of_injective (fun g : Group (orderCarrier.{u} n) ↦ g.mul) fun _ _ h ↦ Group.ext h
  let := Fintype.ofFinite (Group (orderCarrier.{u} n))
  choose Δ hΔ hv using fun g : Group (orderCarrier.{u} n) ↦
    @cor_uniform_group (orderCarrier.{u} n) g inferInstance
  refine ⟨∏ g, Δ g, monic_prod_of_monic _ _ fun g _ ↦ hΔ g, ?_⟩
  intro G _ hG k D _ _ _ _ _ φ S T _ _ _ _ _ _ hS hT h
  have : Finite G := Finite.of_equiv _ φ.symm.toEquiv
  let e : G ≃ orderCarrier.{u} n :=
    (Finite.equivFin G).trans ((finCongr hG).trans Equiv.ulift.symm)
  let g₀ : Group (orderCarrier.{u} n) := e.symm.group
  let ψ : G ≃* orderCarrier.{u} n :=
    { toEquiv := e
      map_mul' := fun a b ↦ by
        show e (a * b) = e (e.symm (e a) * e.symm (e b))
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  let := MulAction.compHom S ψ.symm.toMonoidHom
  let := MulAction.compHom T ψ.symm.toMonoidHom
  have hS' : ∀ (g : D ≃ₐ[k] D) (s : S), g • s = (ψ.symm.trans φ).symm g • s := fun g s ↦ by
    rw [hS]
    show φ.symm g • s = ψ.symm.toMonoidHom ((ψ.symm.trans φ).symm g) • s
    simp
  have hT' : ∀ (g : D ≃ₐ[k] D) (t : T), g • t = (ψ.symm.trans φ).symm g • t := fun g t ↦ by
    rw [hT]
    show φ.symm g • t = ψ.symm.toMonoidHom ((ψ.symm.trans φ).symm g) • t
    simp
  have h1 := (hv g₀ k D (ψ.symm.trans φ) S T hS' hT'
    (isomorphicPermutationModules_transfer ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h)).1
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Δ (Finset.mem_univ g₀)
  rw [hc, map_mul, mul_comm (aeval (lefschetzClass k) (Δ g₀)), mul_assoc, h1, mul_zero]

end P0034
