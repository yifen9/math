module

public import P0033.Corollaries

public section

namespace P0033

open B0103 Finset

variable {n p : ℕ} {e : Fin n → ℕ} [NeZero p]

theorem digits_eq_of_sum_eq (hp : p.Prime)
    (V : (Fin n → ℕ) → ℕ → CyclicProduct p e → UnitAddCircle)
    (hV1 : ∀ r ∈ binomialIndices p e, ∀ j, 1 ≤ j → p ^ (j - 1) • V r j = binomialMap p e r)
    (hV0 : ∀ r ∈ binomialIndices p e, ∀ j, p ^ j • V r j = 0) (R : ℕ) :
    ∀ a a' : (Fin n → ℕ) → ℕ → ℕ, (∀ r j, a r j < p) → (∀ r j, a' r j < p) →
      ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • V r j =
        ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a' r j • V r j →
      ∀ r ∈ binomialIndices p e, ∀ j ∈ Icc 1 R, a r j = a' r j := by
  have hV0' : ∀ r ∈ binomialIndices p e, ∀ j m, j ≤ m → p ^ m • V r j = 0 := by
    intro r hr j m hjm
    rw [show m = (m - j) + j by omega, pow_add, mul_smul, hV0 r hr j, smul_zero]
  induction R with
  | zero =>
    intro a a' _ _ _ r _ j hj
    have := Finset.mem_Icc.1 hj
    omega
  | succ R ih =>
    intro a a' ha ha' h
    have key : ∀ b : (Fin n → ℕ) → ℕ → ℕ,
        p ^ R • (∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 (R + 1), b r j • V r j) =
          ∑ r ∈ binomialIndices p e, b r (R + 1) • binomialMap p e r := by
      intro b
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ R + 1), smul_add]
      have hlow : p ^ R • ∑ j ∈ Icc 1 R, b r j • V r j = 0 := by
        rw [Finset.smul_sum]
        exact Finset.sum_eq_zero fun j hj => by
          rw [smul_comm, hV0' r hr j R (Finset.mem_Icc.1 hj).2, smul_zero]
      have htop := hV1 r hr (R + 1) (by omega)
      rw [Nat.add_sub_cancel] at htop
      rw [hlow, zero_add, smul_comm, htop]
    have hb := key a
    rw [h, key a'] at hb
    have htopeq : ∀ r ∈ binomialIndices p e, a r (R + 1) = a' r (R + 1) := fun r hr =>
      eq_of_sum_binomialMap_eq hp (fun r => ha r (R + 1)) (fun r => ha' r (R + 1)) hb.symm hr
    have hsplit : ∀ b : (Fin n → ℕ) → ℕ → ℕ,
        ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 (R + 1), b r j • V r j =
          ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, b r j • V r j +
            ∑ r ∈ binomialIndices p e, b r (R + 1) • V r (R + 1) := fun b => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_Icc_succ_top (by omega) _
    have hrest : ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • V r j =
        ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a' r j • V r j := by
      have h' := h
      rw [hsplit a, hsplit a'] at h'
      have htops : ∑ r ∈ binomialIndices p e, a r (R + 1) • V r (R + 1) =
          ∑ r ∈ binomialIndices p e, a' r (R + 1) • V r (R + 1) :=
        Finset.sum_congr rfl fun r hr => by rw [htopeq r hr]
      rw [htops] at h'
      exact add_right_cancel h'
    intro r hr j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    rcases Nat.lt_or_ge j (R + 1) with hlt | hge
    · exact ih a a' ha ha' hrest r hr j (Finset.mem_Icc.2 ⟨hj1, by omega⟩)
    · rw [show j = R + 1 by omega]
      exact htopeq r hr


theorem cor_expansion_unique (hp : p.Prime) (R : ℕ) (a a' : (Fin n → ℕ) → ℕ → ℕ)
    (ha : ∀ r j, a r j < p) (ha' : ∀ r j, a' r j < p)
    (h : ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • signedRootMap p e r j =
      ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a' r j • signedRootMap p e r j) :
    ∀ r ∈ binomialIndices p e, ∀ j ∈ Icc 1 R, a r j = a' r j :=
  digits_eq_of_sum_eq hp (fun r j => signedRootMap p e r j)
    (fun _ hr _ hj => nsmul_signedRootMap_eq hp hr hj) (fun _ hr _ => nsmul_signedRootMap hr)
    R a a' ha ha' h

theorem cor_expansion_degree (hp : p.Prime) (he : Monotone e) (R k : ℕ)
    (a : (Fin n → ℕ) → ℕ → ℕ) (ha : ∀ r j, a r j < p) :
    HasDegreeAtMost k
        (∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • signedRootMap p e r j) ↔
      ∀ r ∈ binomialIndices p e, ∀ j ∈ Icc 1 R, a r j ≠ 0 → rootDegree p e r j ≤ k := by
  constructor
  · intro hk r hr j hj hne
    exact rootDegree_le_of_hasDegreeAtMost hp he a ha hk hr hj hne
  · intro h
    refine HasDegreeAtMost.sum _ fun r hr => HasDegreeAtMost.sum _ fun j hj => ?_
    by_cases h0 : a r j = 0
    · rw [h0, zero_smul]
      exact HasDegreeAtMost.zero _
    · exact ((hasDegreeAtMost_signedRootMap hp hr (Finset.mem_Icc.1 hj).1).mono
        (h r hr j hj h0)).nsmul _

theorem sum_Icc_shift {M : Type*} [AddCommMonoid M] (F : ℕ → M) (s : ℕ)
    (hF : ∀ j ≤ s, F j = 0) (t : ℕ) :
    ∑ j ∈ Icc 1 (t + s), F j = ∑ j ∈ Icc 1 t, F (j + s) := by
  induction t with
  | zero =>
    rw [zero_add, Finset.sum_eq_zero (s := Icc 1 s) (f := F)
      fun j hj => hF j (Finset.mem_Icc.1 hj).2]
    simp
  | succ t ih =>
    rw [show t + 1 + s = t + s + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), show t + s + 1 = t + 1 + s by omega]

theorem smul_expansion_shift (s t : ℕ) (c : (Fin n → ℕ) → ℕ → ℕ) :
    p ^ s • (∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 (t + s), c r j • signedRootMap p e r j) =
      ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 t,
        c r (j + s) • (p ^ s • signedRootMap p e r (j + s)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.smul_sum, sum_Icc_shift (fun j => p ^ s • (c r j • signedRootMap p e r j)) s
    (fun j hj => by rw [smul_comm, nsmul_signedRootMap_of_lt hr hj, smul_zero]) t]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem cor_shiftedExpansion_exists (hp : p.Prime) (s t : ℕ) (P : CyclicProduct p e → UnitAddCircle)
    (hP : p ^ t • (P - fun _ => P 0) = 0) :
    ∃ a : (Fin n → ℕ) → ℕ → ℕ, (∀ r j, a r j < p) ∧
      (P - fun _ => P 0) = ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 t,
        a r j • (p ^ s • signedRootMap p e r (j + s)) := by
  have hs1 : 1 ≤ p ^ s := Nat.one_le_pow _ _ hp.pos
  choose g hg using fun x => exists_div_unitAddCircle hs1 (P x - P 0)
  set f : CyclicProduct p e → UnitAddCircle := fun x => g x - g 0 with hfdef
  have hf0 : f 0 = 0 := sub_self _
  have hfs : p ^ s • f = P - fun _ => P 0 := by
    funext x
    simp only [hfdef, Pi.smul_apply, Pi.sub_apply, smul_sub, hg, sub_self, sub_zero]
  have hft : p ^ (t + s) • f = 0 := by
    rw [pow_add, mul_smul, hfs, hP]
  obtain ⟨c, hc, hfc⟩ := exists_expansion hp (t + s) f hft hf0
  refine ⟨fun r j => c r (j + s), fun r j => hc r (j + s), ?_⟩
  rw [← hfs, hfc, smul_expansion_shift]

theorem cor_shiftedExpansion_unique (hp : p.Prime) (s t : ℕ) (a a' : (Fin n → ℕ) → ℕ → ℕ)
    (ha : ∀ r j, a r j < p) (ha' : ∀ r j, a' r j < p)
    (h : ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 t,
        a r j • (p ^ s • signedRootMap p e r (j + s)) =
      ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 t,
        a' r j • (p ^ s • signedRootMap p e r (j + s))) :
    ∀ r ∈ binomialIndices p e, ∀ j ∈ Icc 1 t, a r j = a' r j :=
  digits_eq_of_sum_eq hp (fun r j => p ^ s • signedRootMap p e r (j + s))
    (fun r hr j hj => by
      show p ^ (j - 1) • (p ^ s • signedRootMap p e r (j + s)) = binomialMap p e r
      rw [← mul_smul, ← pow_add, show j - 1 + s = j + s - 1 by omega,
        nsmul_signedRootMap_eq hp hr (by omega)])
    (fun r hr j => by
      show p ^ j • (p ^ s • signedRootMap p e r (j + s)) = 0
      rw [← mul_smul, ← pow_add, nsmul_signedRootMap hr])
    t a a' ha ha' h

theorem cor_shiftedRoot_least (hp : p.Prime) (he : Monotone e) (s t : ℕ)
    (P : CyclicProduct p e → UnitAddCircle) (hP : p ^ t • (P - fun _ => P 0) = 0)
    (a : (Fin n → ℕ) → ℕ → ℕ) (ha : ∀ r j, a r j < p)
    (hPa : (P - fun _ => P 0) = ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 t,
      a r j • (p ^ s • signedRootMap p e r (j + s))) :
    IsLeast {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧ p ^ s • Q = P}
      (((binomialIndices p e ×ˢ Icc 1 t).filter fun z => a z.1 z.2 ≠ 0).sup
        fun z => rootDegree p e z.1 (z.2 + s)) := by
  constructor
  · obtain ⟨c0, hc0⟩ := exists_div_unitAddCircle (Nat.one_le_pow s p hp.pos) (P 0)
    refine ⟨(∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 t, a r j • signedRootMap p e r (j + s)) +
      fun _ => c0, ?_, ?_⟩
    · refine HasDegreeAtMost.add (HasDegreeAtMost.sum _ fun r hr =>
        HasDegreeAtMost.sum _ fun j hj => ?_) (HasDegreeAtMost.const _ _)
      by_cases h0 : a r j = 0
      · rw [h0, zero_smul]
        exact HasDegreeAtMost.zero _
      · have hmem : (r, j) ∈ (binomialIndices p e ×ˢ Icc 1 t).filter
            (fun z => a z.1 z.2 ≠ 0) :=
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr, hj⟩, h0⟩
        exact ((hasDegreeAtMost_signedRootMap hp hr
          (by have := (Finset.mem_Icc.1 hj).1; omega)).mono
          (Finset.le_sup (f := fun z => rootDegree p e z.1 (z.2 + s)) hmem)).nsmul _
    · have h1 : ∑ r ∈ binomialIndices p e,
          p ^ s • ∑ j ∈ Icc 1 t, a r j • signedRootMap p e r (j + s) = P - fun _ => P 0 := by
        rw [hPa]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
      rw [smul_add, Finset.smul_sum, h1]
      funext x
      simp [hc0]
  · rintro k ⟨Q, hQ, hQP⟩
    have hQ0 : p ^ s • Q 0 = P 0 := by
      rw [← hQP]
      rfl
    have hQ's : p ^ s • (Q - fun _ => Q 0) = P - fun _ => P 0 := by
      rw [smul_sub, hQP]
      funext x
      simp [hQ0]
    have hQ'0 : ((Q - fun _ => Q 0 : CyclicProduct p e → UnitAddCircle)) 0 = 0 := by simp
    have hQ't : p ^ (t + s) • (Q - fun _ => Q 0) = 0 := by
      rw [pow_add, mul_smul, hQ's, hP]
    have hQ'k : HasDegreeAtMost k (Q - fun _ => Q 0) := hQ.sub (HasDegreeAtMost.const k (Q 0))
    obtain ⟨c, hc, hQc⟩ := exists_expansion hp (t + s) _ hQ't hQ'0
    have hdeg := (cor_expansion_degree hp he (t + s) k c hc).1 (by rw [← hQc]; exact hQ'k)
    have heq : ∀ r ∈ binomialIndices p e, ∀ j ∈ Icc 1 t, a r j = c r (j + s) := by
      refine cor_shiftedExpansion_unique hp s t a (fun r j => c r (j + s)) ha
        (fun r j => hc r (j + s)) ?_
      rw [← hPa, ← hQ's, hQc, smul_expansion_shift]
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨hr, hj⟩ := Finset.mem_product.1 hz1
    have hj' := Finset.mem_Icc.1 hj
    exact hdeg z.1 hr (z.2 + s) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      (by rw [← heq z.1 hr z.2 hj]; exact hz2)

omit [NeZero p] in
theorem coprimeRoots_all (hp : p.Prime) (he : Monotone e) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hpm : ¬ p ∣ m) {P : CyclicProduct p e → UnitAddCircle} (hP : HasDegreeAtMost k P) :
    ∃ S : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k S ∧ m • S = P := by
  obtain ⟨Q, -, hQ2, hQ3⟩ := polynomialMapStructure_all p hp n e he k
  have hP' : HasDegreeAtMost k (P - fun _ => P 0) := hP.sub (HasDegreeAtMost.const k (P 0))
  obtain ⟨A, ⟨-, -, hA⟩, -⟩ := hQ2 _ hP' (by rw [Pi.sub_apply, sub_self])
  refine (hQ3 m hm P hP A hA).2 fun r _ => ?_
  have hv : padicValNat p m = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hpm
  rw [hv, min_eq_left (Nat.zero_le _), pow_zero]
  exact one_dvd _

theorem cor_shiftedRoot_least_mul (hp : p.Prime) (he : Monotone e) (s t : ℕ)
    (P : CyclicProduct p e → UnitAddCircle) (hP : p ^ t • (P - fun _ => P 0) = 0)
    (a : (Fin n → ℕ) → ℕ → ℕ) (ha : ∀ r j, a r j < p)
    (hPa : (P - fun _ => P 0) = ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 t,
      a r j • (p ^ s • signedRootMap p e r (j + s))) {u : ℕ} (hu : 1 ≤ u) (hpu : ¬ p ∣ u) :
    IsLeast {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
        (p ^ s * u) • Q = P}
      (((binomialIndices p e ×ˢ Icc 1 t).filter fun z => a z.1 z.2 ≠ 0).sup
        fun z => rootDegree p e z.1 (z.2 + s)) := by
  have hset : {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
      (p ^ s * u) • Q = P} =
      {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧ p ^ s • Q = P} := by
    ext k
    constructor
    · rintro ⟨Q, hQ, hQP⟩
      exact ⟨u • Q, hQ.nsmul u, by rw [← mul_smul]; exact hQP⟩
    · rintro ⟨Q, hQ, hQP⟩
      obtain ⟨S, hS, hSQ⟩ := coprimeRoots_all hp he k hu hpu hQ
      exact ⟨S, hS, by rw [mul_smul, hSQ]; exact hQP⟩
  rw [hset]
  exact cor_shiftedRoot_least hp he s t P hP a ha hPa

end P0033
