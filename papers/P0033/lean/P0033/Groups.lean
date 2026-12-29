module

public import P0033.Domain

public section

namespace P0033

open B0103 Finset

theorem card_pi_zmod {ι : Type*} (s : Finset ι) (p : ℕ) (f : ι → ℕ) :
    Nat.card ((i : s) → ZMod (p ^ f i)) = p ^ ∑ i ∈ s, f i := by
  rw [Nat.card_pi]
  simp only [Nat.card_zmod]
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort s f]

theorem cor_polynomials_equiv {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (hmono : Monotone e) (k : ℕ) :
    Nonempty (normalizedPolynomials (CyclicProduct p e) UnitAddCircle k ≃+
      ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨⟨Q, hQ1, hQ2, -⟩, -⟩ := thm_polynomialStructure p hp n e he hmono k
  have hmod : ∀ r : binomialIndices p e, ∀ x : ℕ,
      (x % p ^ orderExponent p e r k) • Q r = x • Q r := by
    intro r x
    have h := mod_addOrderOf_nsmul (Q r) x
    rw [(hQ1 r r.2).2.2.1] at h
    exact h
  obtain ⟨F, hF⟩ : ∃ F : ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)) →+
      (CyclicProduct p e → UnitAddCircle),
      ∀ a, F a = ∑ r : binomialIndices p e, (a r).val • Q r :=
    ⟨{ toFun := fun a => ∑ r : binomialIndices p e, (a r).val • Q r
       map_zero' := by simp
       map_add' := fun a b => by
        show ∑ r : binomialIndices p e, ((a + b) r).val • Q r =
          ∑ r : binomialIndices p e, (a r).val • Q r + ∑ r : binomialIndices p e, (b r).val • Q r
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Pi.add_apply, ZMod.val_add, hmod, add_nsmul] }, fun _ => rfl⟩
  obtain ⟨coef, hcoef⟩ : ∃ coef : ((r : binomialIndices p e) →
      ZMod (p ^ orderExponent p e r k)) → (Fin n → ℕ) → ℕ,
      ∀ a s, coef a s = if h : s ∈ binomialIndices p e then (a ⟨s, h⟩).val else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hFcoef : ∀ a, F a = ∑ s ∈ binomialIndices p e, coef a s • Q s := by
    intro a
    rw [hF, ← Finset.sum_coe_sort (binomialIndices p e)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcoef, dite_eq_left r.2]
  have hcoef_spec : ∀ a, (∀ s ∉ binomialIndices p e, coef a s = 0) ∧
      (∀ s ∈ binomialIndices p e, coef a s < p ^ orderExponent p e s k) := by
    intro a
    refine ⟨fun s hs => by rw [hcoef, dite_eq_right hs], fun s hs => ?_⟩
    rw [hcoef, dite_eq_left hs]
    exact ZMod.val_lt _
  have hmem : ∀ a, F a ∈ normalizedPolynomials (CyclicProduct p e) UnitAddCircle k := by
    intro a
    rw [mem_normalizedPolynomials, hF]
    refine ⟨HasDegreeAtMost.sum _ fun r _ => (hQ1 r r.2).1.nsmul _, ?_⟩
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Pi.smul_apply, (hQ1 r r.2).2.1, smul_zero]
  let F' := F.codRestrict (normalizedPolynomials (CyclicProduct p e) UnitAddCircle k) hmem
  have hinj : Function.Injective F' := by
    intro a b hab
    have hab' : F a = F b := congrArg Subtype.val hab
    have hP := (mem_normalizedPolynomials.1 (hmem a))
    obtain ⟨A, -, huniq⟩ := hQ2 (F a) hP.1 hP.2
    have ea := huniq (coef a) ⟨(hcoef_spec a).1, (hcoef_spec a).2, hFcoef a⟩
    have eb := huniq (coef b) ⟨(hcoef_spec b).1, (hcoef_spec b).2, hab'.trans (hFcoef b)⟩
    funext r
    have h := congrFun (ea.trans eb.symm) r.1
    rw [hcoef, hcoef, dite_eq_left r.2, dite_eq_left r.2] at h
    exact ZMod.val_injective _ h
  have hsurj : Function.Surjective F' := by
    rintro ⟨P, hP⟩
    rw [mem_normalizedPolynomials] at hP
    obtain ⟨A, ⟨-, hAlt, hA⟩, -⟩ := hQ2 P hP.1 hP.2
    refine ⟨fun r => (A r : ZMod (p ^ orderExponent p e r k)), Subtype.ext ?_⟩
    show F _ = P
    rw [hF, hA, ← Finset.sum_coe_sort (binomialIndices p e)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ZMod.val_natCast_of_lt (hAlt r r.2)]
  exact ⟨(AddEquiv.ofBijective F' ⟨hinj, hsurj⟩).symm⟩

theorem cor_card_polynomials {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (hmono : Monotone e) (k : ℕ) :
    Nat.card (normalizedPolynomials (CyclicProduct p e) UnitAddCircle k) =
      p ^ ∑ r ∈ binomialIndices p e, orderExponent p e r k := by
  obtain ⟨φ⟩ := cor_polynomials_equiv hp he hmono k
  rw [Nat.card_congr φ.toEquiv,
    card_pi_zmod (binomialIndices p e) p (fun r => orderExponent p e r k)]

theorem cor_card_augmentationQuotient {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) (hmono : Monotone e) (k : ℕ) :
    Nat.card (augmentationQuotient (CyclicProduct p e) 1 (k + 1)) =
      p ^ ∑ r ∈ binomialIndices p e, orderExponent p e r k := by
  obtain ⟨-, ⟨φ⟩⟩ := thm_polynomialStructure p hp n e he hmono k
  rw [Nat.card_congr φ.toEquiv,
    card_pi_zmod (binomialIndices p e) p (fun r => orderExponent p e r k)]

theorem cor_annihilator {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (hmono : Monotone e) (k N : ℕ) :
    (∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P → P 0 = 0 → N • P = 0) ↔
      p ^ (binomialIndices p e).sup (fun r => orderExponent p e r k) ∣ N := by
  obtain ⟨⟨Q, hQ1, hQ2, -⟩, -⟩ := thm_polynomialStructure p hp n e he hmono k
  constructor
  · intro h
    rcases (binomialIndices p e).eq_empty_or_nonempty with hI | hI
    · rw [hI, Finset.sup_empty, Nat.bot_eq_zero, pow_zero]
      exact one_dvd N
    · obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup _ hI (fun r => orderExponent p e r k)
      rw [hsup, ← (hQ1 r hr).2.2.1]
      exact addOrderOf_dvd_of_nsmul_eq_zero (h (Q r) (hQ1 r hr).1 (hQ1 r hr).2.1)
  · intro hN P hP hP0
    obtain ⟨A, ⟨-, -, hA⟩, -⟩ := hQ2 P hP hP0
    rw [hA, Finset.smul_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hdvd : addOrderOf (Q r) ∣ N := by
      rw [(hQ1 r hr).2.2.1]
      exact (pow_dvd_pow p (Finset.le_sup (f := fun r => orderExponent p e r k) hr)).trans hN
    rw [smul_comm, addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd, smul_zero]

theorem cor_exponent {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (hmono : Monotone e) (k : ℕ) :
    AddMonoid.exponent (normalizedPolynomials (CyclicProduct p e) UnitAddCircle k) =
      p ^ (binomialIndices p e).sup (fun r => orderExponent p e r k) := by
  have key : ∀ N : ℕ,
      (∀ P : normalizedPolynomials (CyclicProduct p e) UnitAddCircle k, N • P = 0) ↔
        p ^ (binomialIndices p e).sup (fun r => orderExponent p e r k) ∣ N := by
    intro N
    rw [← cor_annihilator hp he hmono k N]
    constructor
    · intro hN P hP hP0
      exact congrArg Subtype.val (hN ⟨P, mem_normalizedPolynomials.2 ⟨hP, hP0⟩⟩)
    · intro hN P
      exact Subtype.ext (hN P.1 (mem_normalizedPolynomials.1 P.2).1
        (mem_normalizedPolynomials.1 P.2).2)
  exact Nat.dvd_antisymm (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.2 ((key _).2 dvd_rfl))
    ((key _).1 (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.1 dvd_rfl))

theorem cor_coprimeRoots {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (hmono : Monotone e) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (hpm : ¬ p ∣ m)
    {P : CyclicProduct p e → UnitAddCircle} (hP : HasDegreeAtMost k P) :
    ∃ S : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k S ∧ m • S = P := by
  obtain ⟨⟨Q, -, hQ2, hQ3⟩, -⟩ := thm_polynomialStructure p hp n e he hmono k
  have hP' : HasDegreeAtMost k (P - fun _ => P 0) := hP.sub (HasDegreeAtMost.const k (P 0))
  obtain ⟨A, ⟨-, -, hA⟩, -⟩ := hQ2 _ hP' (by rw [Pi.sub_apply, sub_self])
  refine (hQ3 m hm P hP A hA).2 fun r _ => ?_
  have hv : padicValNat p m = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hpm
  rw [hv, min_eq_left (Nat.zero_le _), pow_zero]
  exact one_dvd _

theorem cor_orderExponent_pos {p n : ℕ} (hp : p.Prime) {e r : Fin n → ℕ}
    (hr : r ∈ binomialIndices p e) (k : ℕ) : 1 ≤ orderExponent p e r k ↔ ∑ i, r i ≤ k := by
  rw [le_orderExponent_iff hp hr le_rfl, rootDegree_one]

theorem cor_factorCount {p n : ℕ} (hp : p.Prime) (e : Fin n → ℕ) (k : ℕ) :
    ((binomialIndices p e).filter fun r => 1 < p ^ orderExponent p e r k).card =
      ((binomialIndices p e).filter fun r => ∑ i, r i ≤ k).card := by
  congr 1
  refine Finset.filter_congr fun r hr => ?_
  rw [← cor_orderExponent_pos hp hr k]
  constructor
  · intro h
    by_contra h0
    rw [Nat.lt_one_iff.1 (not_le.1 h0), pow_zero] at h
    exact lt_irrefl 1 h
  · intro h
    exact one_lt_pow₀ hp.one_lt (by omega)

end P0033
