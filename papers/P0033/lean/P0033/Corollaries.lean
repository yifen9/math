module

public import P0033.Groups

public section

namespace P0033

open B0103 Finset

theorem leastRootDegree_isLeast {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : Monotone e)
    {R : ℕ} (hR : 1 ≤ R) (lam : (Fin n → ℕ) → ZMod p) :
    IsLeast {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
        p ^ (R - 1) • Q = ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r}
      (((binomialIndices p e).filter fun r => lam r ≠ 0).sup fun r => rootDegree p e r R) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨leastRootDegree_mem (e := e) hp hR lam, fun k hk => ?_⟩
  obtain ⟨Q, hQ, hQR⟩ := hk
  exact leastRootDegree_le hp he hR lam hQ hQR

theorem leastRootDegree_isLeast_prod {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ}
    (he : Monotone e) (K : Type*) [AddCommGroup K] {R : ℕ} (hR : 1 ≤ R)
    (lam : (Fin n → ℕ) → ZMod p) :
    IsLeast {k : ℕ | ∃ Q : CyclicProduct p e × K → UnitAddCircle, HasDegreeAtMost k Q ∧
        p ^ (R - 1) • Q =
          fun z => ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r z.1}
      (((binomialIndices p e).filter fun r => lam r ≠ 0).sup fun r => rootDegree p e r R) := by
  rw [rootSet_eq]
  exact leastRootDegree_isLeast hp he hR lam

theorem binomialIndices_fin_zero (p : ℕ) (e : Fin 0 → ℕ) : binomialIndices p e = ∅ := by
  ext r
  constructor
  · intro hr
    exact absurd (funext fun i => Fin.elim0 i : r = 0) (mem_binomialIndices.1 hr).1
  · intro h
    simp at h

theorem cor_fin_zero {p : ℕ} (hp : p.Prime) (e : Fin 0 → ℕ) (k : ℕ) :
    binomialIndices p e = ∅ ∧
      (∀ lam : (Fin 0 → ℕ) → ZMod p, ¬ ∃ r ∈ binomialIndices p e, lam r ≠ 0) ∧
      Subsingleton (augmentationQuotient (CyclicProduct p e) 1 (k + 1)) ∧
      Subsingleton ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)) := by
  have h0 := binomialIndices_fin_zero p e
  have hno : ∀ x, x ∉ binomialIndices p e := fun x hx => by
    rw [h0] at hx
    simp at hx
  have hprod : Subsingleton ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)) :=
    ⟨fun f g => funext fun r => absurd r.2 (hno _)⟩
  obtain ⟨-, ⟨φ⟩⟩ := thm_polynomialStructure p hp 0 e (fun i => Fin.elim0 i)
    (fun a _ _ => Fin.elim0 a) k
  have hA : ∀ lam : (Fin 0 → ℕ) → ZMod p, ¬ ∃ r ∈ binomialIndices p e, lam r ≠ 0 := by
    rintro lam ⟨r, hr, -⟩
    exact hno r hr
  exact ⟨h0, hA, ⟨fun a b => φ.injective (@Subsingleton.elim _ hprod _ _)⟩, hprod⟩

theorem polynomialMapStructure_all :
    ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ), Monotone e → ∀ k : ℕ,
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
  intro p hp n e he k
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨structureMap p e k, fun r hr => ⟨hasDegreeAtMost_structureMap hp hr,
    structureMap_zero hp hr, addOrderOf_structureMap hp hr,
    fun h => nsmul_structureMap_eq hp hr h⟩,
    fun P hP hP0 => exists_unique_coefficients hp he hP hP0,
    fun m hm P hP A hA => roots_iff hp he hm hP A hA⟩

theorem coordinateMap_range {p n : ℕ} [NeZero p] (hp : p.Prime) {e : Fin n → ℕ}
    (he : Monotone e) (k : ℕ) :
    (coordinateMap hp e k).range = (circleEmbedding p e k).range := by
  ext w
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact exists_coordinate (k := k) hp z
  · rintro ⟨m, rfl⟩
    exact exists_coordinateMap_eq (k := k) hp he m

theorem augmentationQuotientStructure_all :
    ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ), Monotone e → ∀ k : ℕ,
      Nonempty (augmentationQuotient (CyclicProduct p e) 1 (k + 1) ≃+
        ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k))) := by
  intro p hp n e he k
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨(AddMonoidHom.ofInjective (coordinateMap_injective (k := k) hp he)).trans
    ((AddEquiv.addSubgroupCongr (coordinateMap_range hp he k)).trans
      (AddMonoidHom.ofInjective (circleEmbedding_injective (p := p) (e := e) (k := k))).symm)⟩

theorem cor_explicitIsomorphism {p n : ℕ} [NeZero p] (hp : p.Prime) {e : Fin n → ℕ}
    (he : Monotone e) (k : ℕ) :
    ∃ φ : augmentationQuotient (CyclicProduct p e) 1 (k + 1) ≃+
        ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)),
      ∀ z, circleEmbedding p e k (φ z) = coordinateMap hp e k z := by
  have hF : ∀ z : augmentationQuotient (CyclicProduct p e) 1 (k + 1),
      ∃ m, circleEmbedding p e k m = coordinateMap hp e k z :=
    fun z => exists_coordinate (k := k) hp z
  choose F hF using hF
  have hadd : ∀ a b, F (a + b) = F a + F b := fun a b =>
    circleEmbedding_injective (p := p) (e := e) (k := k)
      (by rw [map_add, hF, hF, hF, map_add])
  let G := AddMonoidHom.mk' F hadd
  have hG : ∀ z, G z = F z := fun _ => rfl
  have hinj : Function.Injective G := by
    intro a b hab
    rw [hG, hG] at hab
    apply coordinateMap_injective (k := k) hp he
    rw [← hF, ← hF, hab]
  have hsurj : Function.Surjective G := by
    intro m
    obtain ⟨z, hz⟩ := exists_coordinateMap_eq (k := k) hp he m
    refine ⟨z, ?_⟩
    rw [hG]
    apply circleEmbedding_injective (p := p) (e := e) (k := k)
    rw [hF, hz]
  refine ⟨AddEquiv.ofBijective G ⟨hinj, hsurj⟩, fun z => ?_⟩
  show circleEmbedding p e k (G z) = _
  rw [hG, hF]

theorem cor_degreeZero {A B : Type*} [AddCommGroup A] [AddCommGroup B] {P : A → B}
    (hP : HasDegreeAtMost 0 P) (hP0 : P 0 = 0) : P = 0 := by
  funext y
  have h := hP (fun _ => y) 0
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil] at h
  simpa [fwdDiff, hP0] using h

theorem cor_augmentationQuotient_zero (A : Type*) [AddCommGroup A] :
    Subsingleton (augmentationQuotient A 1 1) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  exact (-x + y).2

theorem finalExponent_eq (l : List LiftStep) (C : ℕ) :
    finalExponent l C = C + (l.map LiftStep.liftCount).sum := by
  induction l generalizing C with
  | nil => simp only [finalExponent, List.map_nil, List.sum_nil, add_zero]
  | cons b rest ih =>
    simp only [finalExponent, ih, List.map_cons, List.sum_cons]
    omega

section Remainder

open Polynomial

theorem remainder_order_all {n p : ℕ} {r : Fin n → ℕ} (D : LiftData n) {α : Fin n → ℕ}
    (hge : ∀ i, 0 < r i → r i ≤ α i) :
    ∀ b ∈ D.steps p r α, X ^ D.remainderOrder r α b ∣ b.remainder ∧
      b.remainder.coeff (D.remainderOrder r α b) = D.remainderCoefficient p r α b := by
  intro b hb
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hb
  simp only [LiftData.step_remainder, LiftData.remainderOrder, LiftData.remainderCoefficient,
    LiftData.step_digit]
  obtain ⟨h1, h2⟩ := X_pow_dvd_prod_coeff (D.coordsAtDigit r ℓ)
    (fun i => remainderMonomial p ℓ (r i) (α i)) (fun i => α i - r i)
    (fun i _ => X_pow_dvd_remainderMonomial ℓ (r i) (α i))
  exact ⟨h1, h2.trans (Finset.prod_congr rfl fun i hi =>
    coeff_remainderMonomial ℓ (r i) (hge i (D.mem_coordsAtDigit.1 hi).1))⟩

theorem remainderMonomial_of_lt_all (p ℓ r : ℕ) {m : ℕ} (hm : m < p ^ (ℓ + 1)) :
    remainderMonomial p ℓ r m = if m = r then 1 else 0 := by
  rw [remainderMonomial]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · subst h2
    rw [remainderCoeff_of_lt ℓ m hm, ite_eq_left rfl, Nat.sub_self, pow_zero, one_mul]
  · rw [remainderCoeff_of_lt ℓ r hm, ite_eq_right (Ne.symm h2), mul_zero]

end Remainder

end P0033
