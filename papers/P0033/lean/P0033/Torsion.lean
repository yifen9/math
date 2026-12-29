module

public import P0033.Domain

public section

namespace P0033

open B0103 Finset

theorem cor_torsion {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : ∀ i, 1 ≤ e i)
    (hmono : Monotone e) (k : ℕ) (P : CyclicProduct p e → UnitAddCircle) :
    (HasDegreeAtMost k P ∧ P 0 = 0 ∧ p • P = 0) ↔
      ∃ c : (Fin n → ℕ) → ℕ, (∀ r, c r < p) ∧
        P = ∑ r ∈ (binomialIndices p e).filter (fun r => ∑ i, r i ≤ k),
          c r • binomialMap p e r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨hP, hP0, hPp⟩
    obtain ⟨c, hc, hPc⟩ := eq_sum_binomialMap hp hPp hP0
    refine ⟨c, hc, ?_⟩
    have hle : ∀ r ∈ binomialIndices p e, c r ≠ 0 → ∑ i, r i ≤ k := by
      intro r hr hcr
      have hval : ∀ s, ((c s : ZMod p)).val = c s := fun s => ZMod.val_natCast_of_lt (hc s)
      have hne : (c r : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hcr) hdvd) (not_le.2 (hc r))
      have hk : k ∈ {k : ℕ | ∃ Q : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k Q ∧
          p ^ (1 - 1) • Q =
            ∑ s ∈ binomialIndices p e, ((c s : ZMod p)).val • binomialMap p e s} := by
        refine ⟨P, hP, ?_⟩
        rw [Nat.sub_self, pow_zero, one_smul, hPc]
        exact Finset.sum_congr rfl fun s _ => by rw [hval s]
      have h1 := (cor_rootDegree_group p hp n e he hmono 1 le_rfl (fun s => (c s : ZMod p))
        ⟨r, hr, hne⟩).2 hk
      have hmem : r ∈ (binomialIndices p e).filter (fun s => (c s : ZMod p) ≠ 0) :=
        Finset.mem_filter.2 ⟨hr, hne⟩
      have h3 : rootDegree p e r 1 ≤ k :=
        le_trans (Finset.le_sup (f := fun s => rootDegree p e s 1) hmem) h1
      rw [rootDegree_one] at h3
      exact h3
    rw [hPc]
    refine (Finset.sum_filter_of_ne fun r hr hne => hle r hr ?_).symm
    intro hcr
    exact hne (by simp [hcr])
  · rintro ⟨c, -, rfl⟩
    refine ⟨HasDegreeAtMost.sum _ fun r hr => ?_, ?_, ?_⟩
    · rw [Finset.mem_filter] at hr
      exact ((hasDegreeAtMost_binomialMap hp (mem_binomialIndices.1 hr.1).2).mono hr.2).nsmul _
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Pi.smul_apply,
        binomialMap_zero_point hp (mem_binomialIndices.1 (Finset.mem_filter.1 hr).1).1,
        smul_zero]
    · rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [smul_comm, nsmul_binomialMap, smul_zero]

end P0033
