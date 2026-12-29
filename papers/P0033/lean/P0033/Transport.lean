module

public import P0033.Domain
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace P0033

open B0103 Finset

section Perm

variable {p n : ℕ} (e : Fin n → ℕ) (σ : Equiv.Perm (Fin n))

def coordEquiv (p : ℕ) : CyclicProduct p e ≃+ CyclicProduct p (fun i => e (σ i)) :=
  { (Equiv.piCongrLeft (fun j => ZMod (p ^ e j)) σ).symm with
    map_add' := fun _ _ => funext fun _ => rfl }

theorem coordEquiv_apply (x : CyclicProduct p e) (i : Fin n) :
    coordEquiv e σ p x i = x (σ i) :=
  rfl

def indexEquiv : (Fin n → ℕ) ≃ (Fin n → ℕ) where
  toFun r i := r (σ i)
  invFun s j := s (σ.symm j)
  left_inv r := funext fun j => by simp
  right_inv s := funext fun i => by simp

theorem indexEquiv_apply (r : Fin n → ℕ) (i : Fin n) : indexEquiv σ r i = r (σ i) :=
  rfl

theorem mem_binomialIndices_perm {r : Fin n → ℕ} :
    indexEquiv σ r ∈ binomialIndices p (fun i => e (σ i)) ↔ r ∈ binomialIndices p e := by
  rw [mem_binomialIndices, mem_binomialIndices]
  constructor
  · rintro ⟨h0, hlt⟩
    refine ⟨fun hr => h0 (by rw [hr]; rfl), fun j => ?_⟩
    have h := hlt (σ.symm j)
    simpa [indexEquiv_apply] using h
  · rintro ⟨h0, hlt⟩
    refine ⟨fun hr => h0 ?_, fun i => hlt (σ i)⟩
    funext j
    have h := congrFun hr (σ.symm j)
    simpa [indexEquiv_apply] using h

theorem binomialMap_perm (r : Fin n → ℕ) (x : CyclicProduct p e) :
    binomialMap p (fun i => e (σ i)) (indexEquiv σ r) (coordEquiv e σ p x) =
      binomialMap p e r x := by
  have h : ∏ i, ((coordEquiv e σ p x) i).val.choose (indexEquiv σ r i) =
      ∏ i, (x i).val.choose (r i) :=
    Equiv.prod_comp σ (fun j => (x j).val.choose (r j))
  unfold binomialMap
  rw [h]

theorem sup_perm {α : Type*} [SemilatticeSup α] [OrderBot α] (g : Fin n → α) :
    (univ : Finset (Fin n)).sup (fun i => g (σ i)) = univ.sup g :=
  calc (univ : Finset (Fin n)).sup (fun i => g (σ i)) = (univ.map σ.toEmbedding).sup g :=
        (Finset.sup_map univ σ.toEmbedding g).symm
    _ = univ.sup g := by rw [Finset.map_univ_equiv]

theorem rootDegree_perm (r : Fin n → ℕ) (R : ℕ) :
    rootDegree p (fun i => e (σ i)) (indexEquiv σ r) R = rootDegree p e r R := by
  unfold rootDegree layerWeight
  simp only [indexEquiv_apply]
  rw [Equiv.sum_comp σ r]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  exact sup_perm σ (fun i => if 0 < r i ∧ e i - Nat.log p (r i) ≤ v then
    (p - 1) * p ^ Nat.log p (r i) else 0)

theorem orderExponent_perm (r : Fin n → ℕ) (k : ℕ) :
    orderExponent p (fun i => e (σ i)) (indexEquiv σ r) k = orderExponent p e r k := by
  unfold orderExponent
  simp only [rootDegree_perm]
  rw [sup_perm σ e]

def compHom (p : ℕ) :
    (CyclicProduct p (fun i => e (σ i)) → UnitAddCircle) →+
      (CyclicProduct p e → UnitAddCircle) where
  toFun f := f ∘ coordEquiv e σ p
  map_zero' := rfl
  map_add' _ _ := rfl

theorem compHom_injective : Function.Injective (compHom e σ p) := by
  intro f g h
  funext y
  obtain ⟨x, rfl⟩ := (coordEquiv e σ p).surjective y
  exact congrFun h x

theorem sum_binomialMap_perm (lam : (Fin n → ℕ) → ZMod p) (x : CyclicProduct p e) :
    (∑ s ∈ binomialIndices p (fun i => e (σ i)), (lam ((indexEquiv σ).symm s)).val •
        binomialMap p (fun i => e (σ i)) s) (coordEquiv e σ p x) =
      (∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r) x := by
  rw [Finset.sum_apply, Finset.sum_apply]
  symm
  refine Finset.sum_equiv (indexEquiv σ) (fun r => (mem_binomialIndices_perm e σ).symm) ?_
  intro r _
  rw [Pi.smul_apply, Pi.smul_apply, Equiv.symm_apply_apply, binomialMap_perm]

theorem sum_comp_perm (A : (Fin n → ℕ) → ℕ)
    (Q : (Fin n → ℕ) → CyclicProduct p (fun i => e (σ i)) → UnitAddCircle) :
    ∑ r ∈ binomialIndices p e, A r • (Q (indexEquiv σ r) ∘ coordEquiv e σ p) =
      (∑ s ∈ binomialIndices p (fun i => e (σ i)), A ((indexEquiv σ).symm s) • Q s) ∘
        coordEquiv e σ p := by
  funext x
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_equiv (indexEquiv σ) (fun r => (mem_binomialIndices_perm e σ).symm)
    (fun r _ => by rw [Equiv.symm_apply_apply])

theorem rootSetGroup_perm (R : ℕ) (lam : (Fin n → ℕ) → ZMod p) :
    {k : ℕ | ∃ Q : CyclicProduct p (fun i => e (σ i)) → UnitAddCircle, HasDegreeAtMost k Q ∧
        p ^ (R - 1) • Q = ∑ s ∈ binomialIndices p (fun i => e (σ i)),
          (lam ((indexEquiv σ).symm s)).val • binomialMap p (fun i => e (σ i)) s} =
      {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
        p ^ (R - 1) • Q = ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r} := by
  ext k
  constructor
  · rintro ⟨Q, hQ, hQe⟩
    refine ⟨Q ∘ coordEquiv e σ p, hQ.comp (coordEquiv e σ p).toAddMonoidHom, ?_⟩
    funext x
    rw [← sum_binomialMap_perm e σ lam x]
    exact congrFun hQe (coordEquiv e σ p x)
  · rintro ⟨Q, hQ, hQe⟩
    refine ⟨Q ∘ (coordEquiv e σ p).symm,
      hQ.comp (coordEquiv e σ p).symm.toAddMonoidHom, ?_⟩
    funext y
    obtain ⟨x, rfl⟩ := (coordEquiv e σ p).surjective y
    rw [sum_binomialMap_perm e σ lam x]
    have h := congrFun hQe x
    simpa using h

theorem sup_filter_perm (R : ℕ) (lam : (Fin n → ℕ) → ZMod p) :
    ((binomialIndices p (fun i => e (σ i))).filter
        fun s => lam ((indexEquiv σ).symm s) ≠ 0).sup
        (fun s => rootDegree p (fun i => e (σ i)) s R) =
      ((binomialIndices p e).filter fun r => lam r ≠ 0).sup (fun r => rootDegree p e r R) := by
  apply le_antisymm
  · refine Finset.sup_le fun s hs => ?_
    rw [Finset.mem_filter] at hs
    obtain ⟨r, rfl⟩ := (indexEquiv σ).surjective s
    rw [Equiv.symm_apply_apply] at hs
    rw [rootDegree_perm]
    exact Finset.le_sup (f := fun r => rootDegree p e r R)
      (Finset.mem_filter.2 ⟨(mem_binomialIndices_perm e σ).1 hs.1, hs.2⟩)
  · refine Finset.sup_le fun r hr => ?_
    rw [Finset.mem_filter] at hr
    rw [← rootDegree_perm e σ r R]
    exact Finset.le_sup (f := fun s => rootDegree p (fun i => e (σ i)) s R)
      (Finset.mem_filter.2 ⟨(mem_binomialIndices_perm e σ).2 hr.1, by
        rw [Equiv.symm_apply_apply]
        exact hr.2⟩)

end Perm

theorem cor_rootDegree_unordered : ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ),
    (∀ i, 1 ≤ e i) → ∀ (K : Type) [AddCommGroup K] (R : ℕ), 1 ≤ R →
    ∀ lam : (Fin n → ℕ) → ZMod p, (∃ r ∈ binomialIndices p e, lam r ≠ 0) →
      IsLeast {k : ℕ | ∃ Q : CyclicProduct p e × K → UnitAddCircle, HasDegreeAtMost k Q ∧
          p ^ (R - 1) • Q =
            fun z => ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r z.1}
        (((binomialIndices p e).filter fun r => lam r ≠ 0).sup fun r => rootDegree p e r R) := by
  intro p hp n e he K _ R hR lam hlam
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (fun i => e (σ i)) :=
    ⟨Tuple.sort e, Tuple.monotone_sort e⟩
  obtain ⟨r, hr, hr0⟩ := hlam
  have hne : ∃ s ∈ binomialIndices p (fun i => e (σ i)), lam ((indexEquiv σ).symm s) ≠ 0 :=
    ⟨indexEquiv σ r, (mem_binomialIndices_perm e σ).2 hr, by
      rw [Equiv.symm_apply_apply]
      exact hr0⟩
  have h := cor_rootDegree_group p hp n (fun i => e (σ i)) (fun i => he (σ i)) hσ R hR
    (fun s => lam ((indexEquiv σ).symm s)) hne
  rw [rootSetGroup_perm, sup_filter_perm] at h
  rw [rootSet_eq]
  exact h

theorem cor_polynomialStructure_unordered {p n : ℕ} (hp : p.Prime) (e : Fin n → ℕ)
    (he : ∀ i, 1 ≤ e i) (k : ℕ) :
    ∃ Q : (Fin n → ℕ) → CyclicProduct p e → UnitAddCircle,
      (∀ r ∈ binomialIndices p e, HasDegreeAtMost k (Q r) ∧ Q r 0 = 0 ∧
        addOrderOf (Q r) = p ^ orderExponent p e r k ∧
        (1 ≤ orderExponent p e r k →
          p ^ (orderExponent p e r k - 1) • Q r = binomialMap p e r)) ∧
      (∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P → P 0 = 0 →
        ∃! A : (Fin n → ℕ) → ℕ, (∀ r ∉ binomialIndices p e, A r = 0) ∧
          (∀ r ∈ binomialIndices p e, A r < p ^ orderExponent p e r k) ∧
          P = ∑ r ∈ binomialIndices p e, A r • Q r) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P →
        ∀ A : (Fin n → ℕ) → ℕ, (P - fun _ => P 0) = ∑ r ∈ binomialIndices p e, A r • Q r →
          ((∃ S : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k S ∧ m • S = P) ↔
            ∀ r ∈ binomialIndices p e,
              p ^ min (padicValNat p m) (orderExponent p e r k) ∣ A r) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (fun i => e (σ i)) :=
    ⟨Tuple.sort e, Tuple.monotone_sort e⟩
  obtain ⟨⟨Q', hQ1, hQ2, hQ3⟩, -⟩ :=
    thm_polynomialStructure p hp n (fun i => e (σ i)) (fun i => he (σ i)) hσ k
  obtain ⟨Q, hQdef⟩ : ∃ Q : (Fin n → ℕ) → CyclicProduct p e → UnitAddCircle,
      ∀ r, Q r = Q' (indexEquiv σ r) ∘ coordEquiv e σ p := ⟨_, fun _ => rfl⟩
  have hsum : ∀ A : (Fin n → ℕ) → ℕ, ∑ r ∈ binomialIndices p e, A r • Q r =
      (∑ s ∈ binomialIndices p (fun i => e (σ i)), A ((indexEquiv σ).symm s) • Q' s) ∘
        coordEquiv e σ p := by
    intro A
    simp only [hQdef]
    exact sum_comp_perm e σ A Q'
  have hcomp : ∀ {P : CyclicProduct p e → UnitAddCircle}, HasDegreeAtMost k P →
      HasDegreeAtMost k (P ∘ (coordEquiv e σ p).symm) :=
    fun hP => hP.comp (coordEquiv e σ p).symm.toAddMonoidHom
  refine ⟨Q, fun r hr => ?_, fun P hP hP0 => ?_, fun m hm P hP A hA => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hQ1 _ ((mem_binomialIndices_perm e σ).2 hr)
    rw [orderExponent_perm] at h3 h4
    rw [hQdef]
    refine ⟨h1.comp (coordEquiv e σ p).toAddMonoidHom, ?_, ?_, fun hl => ?_⟩
    · rw [Function.comp_apply, map_zero, h2]
    · rw [← h3]
      exact addOrderOf_injective (compHom e σ p) (compHom_injective e σ) _
    · funext x
      have h := congrFun (h4 hl) (coordEquiv e σ p x)
      rw [binomialMap_perm] at h
      exact h
  · have hP0' : (P ∘ (coordEquiv e σ p).symm) 0 = 0 := by
      rw [Function.comp_apply, map_zero, hP0]
    obtain ⟨A', ⟨hA'0, hA'lt, hA'⟩, huniq⟩ := hQ2 _ (hcomp hP) hP0'
    refine ⟨fun r => A' (indexEquiv σ r), ⟨fun r hr => hA'0 _ ?_, fun r hr => ?_, ?_⟩, ?_⟩
    · exact fun h => hr ((mem_binomialIndices_perm e σ).1 h)
    · rw [← orderExponent_perm e σ r k]
      exact hA'lt _ ((mem_binomialIndices_perm e σ).2 hr)
    · rw [hsum]
      simp only [Equiv.apply_symm_apply]
      rw [← hA']
      funext x
      simp
    · rintro B ⟨hB0, hBlt, hB⟩
      have hB' : P ∘ (coordEquiv e σ p).symm =
          ∑ s ∈ binomialIndices p (fun i => e (σ i)), B ((indexEquiv σ).symm s) • Q' s := by
        rw [hB, hsum]
        funext y
        simp
      have hmemB : ∀ s ∈ binomialIndices p (fun i => e (σ i)),
          (indexEquiv σ).symm s ∈ binomialIndices p e := fun s hs =>
        (mem_binomialIndices_perm e σ).1 (by rwa [Equiv.apply_symm_apply])
      have hBB := huniq (fun s => B ((indexEquiv σ).symm s))
        ⟨fun s hs => hB0 _ fun h => hs (by
            have h' := (mem_binomialIndices_perm e σ).2 h
            rwa [Equiv.apply_symm_apply] at h'),
          fun s hs => by
            have h := hBlt _ (hmemB s hs)
            rwa [← orderExponent_perm e σ, Equiv.apply_symm_apply] at h,
          hB'⟩
      funext r
      have h := congrFun hBB (indexEquiv σ r)
      simpa using h
  · have hA' : (P ∘ (coordEquiv e σ p).symm - fun _ => (P ∘ (coordEquiv e σ p).symm) 0) =
        ∑ s ∈ binomialIndices p (fun i => e (σ i)), A ((indexEquiv σ).symm s) • Q' s := by
      funext y
      have h := congrFun hA ((coordEquiv e σ p).symm y)
      rw [hsum] at h
      simpa using h
    have key := hQ3 m hm _ (hcomp hP) _ hA'
    constructor
    · rintro ⟨S, hS, hSP⟩ r hr
      have h := key.1 ⟨S ∘ (coordEquiv e σ p).symm, hcomp hS,
        funext fun x => congrArg (fun f => f ((coordEquiv e σ p).symm x)) hSP⟩
        (indexEquiv σ r) ((mem_binomialIndices_perm e σ).2 hr)
      rwa [orderExponent_perm, Equiv.symm_apply_apply] at h
    · intro hdiv
      obtain ⟨S', hS', hS'P⟩ := key.2 fun s hs => by
        have hs' : (indexEquiv σ).symm s ∈ binomialIndices p e :=
          (mem_binomialIndices_perm e σ).1 (by rwa [Equiv.apply_symm_apply])
        have h := hdiv _ hs'
        rwa [← orderExponent_perm e σ, Equiv.apply_symm_apply] at h
      refine ⟨S' ∘ coordEquiv e σ p, hS'.comp (coordEquiv e σ p).toAddMonoidHom, ?_⟩
      funext x
      have h := congrFun hS'P (coordEquiv e σ p x)
      simpa using h

section Augmentation

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem augmentationMap_mapDomain (f : A ≃+ B) (y : AddMonoidAlgebra ℤ A) :
    augmentationMap B (AddMonoidAlgebra.mapDomainRingEquiv ℤ f y) = augmentationMap A y := by
  refine AddMonoidAlgebra.induction_linear (motive := fun y : AddMonoidAlgebra ℤ A =>
    augmentationMap B (AddMonoidAlgebra.mapDomainRingEquiv ℤ f y) = augmentationMap A y)
    y ?_ ?_ ?_
  · rw [map_zero, map_zero, map_zero]
  · intro u v hu hv
    rw [map_add, map_add, map_add, hu, hv]
  · intro a c
    rw [AddMonoidAlgebra.mapDomainRingEquiv_single, augmentationMap_single,
      augmentationMap_single]

theorem map_augmentationIdeal (f : A ≃+ B) :
    Ideal.map (AddMonoidAlgebra.mapDomainRingEquiv ℤ f) (augmentationIdeal A) =
      augmentationIdeal B := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, mem_augmentationIdeal, augmentationMap_mapDomain]
    exact mem_augmentationIdeal.1 hy
  · intro z hz
    have h : (AddMonoidAlgebra.mapDomainRingEquiv ℤ f).symm z ∈ augmentationIdeal A := by
      rw [mem_augmentationIdeal, ← augmentationMap_mapDomain f, RingEquiv.apply_symm_apply]
      exact mem_augmentationIdeal.1 hz
    have h' := Ideal.mem_map_of_mem (AddMonoidAlgebra.mapDomainRingEquiv ℤ f) h
    rwa [RingEquiv.apply_symm_apply] at h'

theorem mem_augmentationIdeal_pow_iff (f : A ≃+ B) (c : ℕ) (y : AddMonoidAlgebra ℤ A) :
    AddMonoidAlgebra.mapDomainRingEquiv ℤ f y ∈ augmentationIdeal B ^ c ↔
      y ∈ augmentationIdeal A ^ c := by
  rw [← map_augmentationIdeal f, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rwa [← (AddMonoidAlgebra.mapDomainRingEquiv ℤ f).injective hxy]
  · intro hy
    exact ⟨y, hy, rfl⟩

noncomputable def augmentationPowEquiv (f : A ≃+ B) (c : ℕ) :
    (augmentationIdeal A ^ c).toAddSubgroup ≃+ (augmentationIdeal B ^ c).toAddSubgroup where
  toFun y := ⟨AddMonoidAlgebra.mapDomainRingEquiv ℤ f y,
    (mem_augmentationIdeal_pow_iff f c y).2 y.2⟩
  invFun z := ⟨(AddMonoidAlgebra.mapDomainRingEquiv ℤ f).symm z,
    (mem_augmentationIdeal_pow_iff f c _).1 (by
      rw [RingEquiv.apply_symm_apply]
      exact z.2)⟩
  left_inv y := Subtype.ext (RingEquiv.symm_apply_apply _ _)
  right_inv z := Subtype.ext (RingEquiv.apply_symm_apply _ _)
  map_add' y z := Subtype.ext (map_add (AddMonoidAlgebra.mapDomainRingEquiv ℤ f)
    (y : AddMonoidAlgebra ℤ A) z)

noncomputable def augmentationQuotientCongr (f : A ≃+ B) (a b : ℕ) :
    augmentationQuotient A a b ≃+ augmentationQuotient B a b :=
  QuotientAddGroup.congr _ _ (augmentationPowEquiv f a) (by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_augmentationIdeal_pow_iff f b (y : AddMonoidAlgebra ℤ A)).2 hy
    · intro hz
      refine ⟨(augmentationPowEquiv f a).symm z, ?_, (augmentationPowEquiv f a).apply_symm_apply z⟩
      have h : AddMonoidAlgebra.mapDomainRingEquiv ℤ f
          ((AddMonoidAlgebra.mapDomainRingEquiv ℤ f).symm z) ∈ augmentationIdeal B ^ b := by
        rw [RingEquiv.apply_symm_apply]
        exact hz
      exact (mem_augmentationIdeal_pow_iff f b _).1 h)

end Augmentation

section Product

variable {p n : ℕ} (e : Fin n → ℕ) (σ : Equiv.Perm (Fin n))

def indexSubtypeEquiv : binomialIndices p e ≃ binomialIndices p (fun i => e (σ i)) :=
  (indexEquiv σ).subtypeEquiv fun _ => (mem_binomialIndices_perm e σ).symm

noncomputable def productEquiv (k : ℕ) :
    ((s : binomialIndices p (fun i => e (σ i))) →
        ZMod (p ^ orderExponent p (fun i => e (σ i)) s k)) ≃+
      ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)) :=
  AddEquiv.trans
    ({ (Equiv.piCongrLeft (fun s : binomialIndices p (fun i => e (σ i)) =>
          ZMod (p ^ orderExponent p (fun i => e (σ i)) s k)) (indexSubtypeEquiv e σ)).symm with
        map_add' := fun _ _ => funext fun _ => rfl } :
      ((s : binomialIndices p (fun i => e (σ i))) →
          ZMod (p ^ orderExponent p (fun i => e (σ i)) s k)) ≃+
        ((r : binomialIndices p e) →
          ZMod (p ^ orderExponent p (fun i => e (σ i)) (indexSubtypeEquiv e σ r) k)))
    (AddEquiv.piCongrRight fun r => (ZMod.ringEquivCongr
      (congrArg (fun l => p ^ l) (orderExponent_perm e σ (r : Fin n → ℕ) k))).toAddEquiv)

end Product

theorem cor_augmentationQuotient_unordered {p n : ℕ} (hp : p.Prime) (e : Fin n → ℕ)
    (he : ∀ i, 1 ≤ e i) (k : ℕ) :
    Nonempty (augmentationQuotient (CyclicProduct p e) 1 (k + 1) ≃+
      ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k))) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (fun i => e (σ i)) :=
    ⟨Tuple.sort e, Tuple.monotone_sort e⟩
  obtain ⟨-, ⟨ψ⟩⟩ :=
    thm_polynomialStructure p hp n (fun i => e (σ i)) (fun i => he (σ i)) hσ k
  exact ⟨(augmentationQuotientCongr (coordEquiv e σ p) 1 (k + 1)).trans
    (ψ.trans (productEquiv e σ k))⟩

theorem cor_structure_unordered : ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ),
    (∀ i, 1 ≤ e i) → ∀ k : ℕ,
    (∃ Q : (Fin n → ℕ) → CyclicProduct p e → UnitAddCircle,
      (∀ r ∈ binomialIndices p e, HasDegreeAtMost k (Q r) ∧ Q r 0 = 0 ∧
        addOrderOf (Q r) = p ^ orderExponent p e r k ∧
        (1 ≤ orderExponent p e r k →
          p ^ (orderExponent p e r k - 1) • Q r = binomialMap p e r)) ∧
      (∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P → P 0 = 0 →
        ∃! A : (Fin n → ℕ) → ℕ, (∀ r ∉ binomialIndices p e, A r = 0) ∧
          (∀ r ∈ binomialIndices p e, A r < p ^ orderExponent p e r k) ∧
          P = ∑ r ∈ binomialIndices p e, A r • Q r) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P →
        ∀ A : (Fin n → ℕ) → ℕ, (P - fun _ => P 0) = ∑ r ∈ binomialIndices p e, A r • Q r →
          ((∃ S : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k S ∧ m • S = P) ↔
            ∀ r ∈ binomialIndices p e,
              p ^ min (padicValNat p m) (orderExponent p e r k) ∣ A r)) ∧
    Nonempty (augmentationQuotient (CyclicProduct p e) 1 (k + 1) ≃+
      ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k))) :=
  fun _ hp _ e he k =>
    ⟨cor_polynomialStructure_unordered hp e he k, cor_augmentationQuotient_unordered hp e he k⟩

theorem cor_rootDegree_group_unordered : ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ),
    (∀ i, 1 ≤ e i) → ∀ R : ℕ, 1 ≤ R →
    ∀ lam : (Fin n → ℕ) → ZMod p, (∃ r ∈ binomialIndices p e, lam r ≠ 0) →
      IsLeast {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
          p ^ (R - 1) • Q = ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r}
        (((binomialIndices p e).filter fun r => lam r ≠ 0).sup fun r => rootDegree p e r R) := by
  intro p hp n e he R hR lam hlam
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (fun i => e (σ i)) :=
    ⟨Tuple.sort e, Tuple.monotone_sort e⟩
  obtain ⟨r, hr, hr0⟩ := hlam
  have hne : ∃ s ∈ binomialIndices p (fun i => e (σ i)), lam ((indexEquiv σ).symm s) ≠ 0 :=
    ⟨indexEquiv σ r, (mem_binomialIndices_perm e σ).2 hr, by
      rw [Equiv.symm_apply_apply]
      exact hr0⟩
  have h := cor_rootDegree_group p hp n (fun i => e (σ i)) (fun i => he (σ i)) hσ R hR
    (fun s => lam ((indexEquiv σ).symm s)) hne
  rw [rootSetGroup_perm, sup_filter_perm] at h
  exact h

end P0033
