module

public import P0033.Basic

public section

namespace P0033

open B0103 Finset

theorem rootSet_eq {p n : ℕ} (e : Fin n → ℕ) (K : Type*) [AddCommGroup K] (R : ℕ)
    (lam : (Fin n → ℕ) → ZMod p) :
    {k : ℕ | ∃ Q : CyclicProduct p e × K → UnitAddCircle, HasDegreeAtMost k Q ∧
        p ^ (R - 1) • Q =
          fun z => ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r z.1} =
      {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
        p ^ (R - 1) • Q = ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r} := by
  ext k
  constructor
  · rintro ⟨Q, hQ, hQe⟩
    refine ⟨Q ∘ AddMonoidHom.inl (CyclicProduct p e) K, hQ.comp _, ?_⟩
    funext x
    have h := congrFun hQe (x, 0)
    simpa using h
  · rintro ⟨Q, hQ, hQe⟩
    refine ⟨Q ∘ AddMonoidHom.fst (CyclicProduct p e) K, hQ.comp _, ?_⟩
    funext z
    have h := congrFun hQe z.1
    simpa using h

theorem cor_rootDegree_anyDomain : ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ),
    (∀ i, 1 ≤ e i) → Monotone e → ∀ (K : Type) [AddCommGroup K] (R : ℕ), 1 ≤ R →
    ∀ lam : (Fin n → ℕ) → ZMod p, (∃ r ∈ binomialIndices p e, lam r ≠ 0) →
      IsLeast {k : ℕ | ∃ Q : CyclicProduct p e × K → UnitAddCircle, HasDegreeAtMost k Q ∧
          p ^ (R - 1) • Q =
            fun z => ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r z.1}
        (((binomialIndices p e).filter fun r => lam r ≠ 0).sup fun r => rootDegree p e r R) := by
  intro p hp n e he hmono K _ R hR lam hlam
  have h := thm_leastRootDegree p hp n e he hmono PUnit R hR lam hlam
  rw [rootSet_eq] at h
  rw [rootSet_eq]
  exact h

theorem cor_rootDegree_group : ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ),
    (∀ i, 1 ≤ e i) → Monotone e → ∀ R : ℕ, 1 ≤ R →
    ∀ lam : (Fin n → ℕ) → ZMod p, (∃ r ∈ binomialIndices p e, lam r ≠ 0) →
      IsLeast {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
          p ^ (R - 1) • Q = ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r}
        (((binomialIndices p e).filter fun r => lam r ≠ 0).sup fun r => rootDegree p e r R) := by
  intro p hp n e he hmono R hR lam hlam
  have h := thm_leastRootDegree p hp n e he hmono PUnit R hR lam hlam
  rw [rootSet_eq] at h
  exact h

theorem cor_singleRoot {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (hmono : Monotone e) {r : Fin n → ℕ} (hr : r ∈ binomialIndices p e) {R : ℕ}
    (hR : 1 ≤ R) :
    IsLeast {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
      p ^ (R - 1) • Q = binomialMap p e r} (rootDegree p e r R) := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : (Fin n → ℕ) → ZMod p,
      ∀ s, lam s = if s = r then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hsum : ∑ s ∈ binomialIndices p e, (lam s).val • binomialMap p e s =
      binomialMap p e r := by
    rw [Finset.sum_eq_single r]
    · rw [hlam, ite_eq_left rfl, ZMod.val_one, one_smul]
    · intro s _ hs
      rw [hlam, ite_eq_right hs, ZMod.val_zero, zero_smul]
    · intro h
      exact absurd hr h
  have hfil : (binomialIndices p e).filter (fun s => lam s ≠ 0) = {r} := by
    ext s
    rw [Finset.mem_filter, Finset.mem_singleton, hlam]
    constructor
    · rintro ⟨_, hs⟩
      by_contra hne
      exact hs (ite_eq_right hne)
    · rintro rfl
      exact ⟨hr, by rw [ite_eq_left rfl]; exact one_ne_zero⟩
  have hne : ∃ s ∈ binomialIndices p e, lam s ≠ 0 :=
    ⟨r, hr, by rw [hlam, ite_eq_left rfl]; exact one_ne_zero⟩
  have h := cor_rootDegree_group p hp n e he hmono R hR lam hne
  rw [hsum, hfil, Finset.sup_singleton] at h
  exact h

theorem cor_degree_binomialMap {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (hmono : Monotone e) {r : Fin n → ℕ} (hr : r ∈ binomialIndices p e) :
    IsLeast {k : ℕ | HasDegreeAtMost k (binomialMap p e r)} (∑ i, r i) := by
  refine ⟨hasDegreeAtMost_binomialMap hp (mem_binomialIndices.1 hr).2, fun k hk => ?_⟩
  have hk' : k ∈ {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
      p ^ (1 - 1) • Q = binomialMap p e r} :=
    ⟨binomialMap p e r, hk, by rw [Nat.sub_self, pow_zero, one_smul]⟩
  have h := (cor_singleRoot hp he hmono hr le_rfl).2 hk'
  rw [rootDegree_one] at h
  exact h

theorem cor_degree_signedRootMap {p n : ℕ} [NeZero p] (hp : p.Prime) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) (hmono : Monotone e) {r : Fin n → ℕ} (hr : r ∈ binomialIndices p e)
    {R : ℕ} (hR : 1 ≤ R) :
    IsLeast {k : ℕ | HasDegreeAtMost k (signedRootMap p e r R)} (rootDegree p e r R) :=
  ⟨hasDegreeAtMost_signedRootMap hp hr hR, fun _ hk =>
    (cor_singleRoot hp he hmono hr hR).2 ⟨signedRootMap p e r R, hk,
      nsmul_signedRootMap_eq hp hr hR⟩⟩

theorem cor_degree_rootMapOf {p n : ℕ} [NeZero p] (hp : p.Prime) {e : Fin n → ℕ}
    (he : ∀ i, 1 ≤ e i) (hmono : Monotone e) {r : Fin n → ℕ} (hr : r ∈ binomialIndices p e)
    {R : ℕ} (hR : 1 ≤ R) :
    IsLeast {k : ℕ | HasDegreeAtMost k (rootMapOf p e r R)} (rootDegree p e r R) := by
  refine ⟨hasDegreeAtMost_rootMapOf hp hr hR, fun k hk => ?_⟩
  have hk' : HasDegreeAtMost k (signedRootMap p e r R) := by
    rw [signedRootMap]
    exact HasDegreeAtMost.zsmul hk _
  exact (cor_degree_signedRootMap hp he hmono hr hR).2 hk'

end P0033
