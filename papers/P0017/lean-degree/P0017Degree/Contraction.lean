module

public import P0017Degree.Theorems

public section

namespace P0017Degree

open B0073 B0073.Network

section

open Classical

theorem achievesRate_of_degreeReduction_of_one_le {N : Network} (hcap : ∀ e, 1 ≤ N.cap e)
    {K : Type*} [Field K] {m n : ℕ} (h : (B0083.Network.degreeReduction N).AchievesRate K m n) :
    N.AchievesRate K m n := by
  obtain ⟨C, hC, hload⟩ := h
  refine ⟨C.flatMap (contractTransmission (B0083.Network.contractEdge N)),
    isLinearCode_contract (ψ := B0083.Network.contractVertex N) ?_ ?_ (fun _ => rfl)
      (fun _ => rfl) hC, fun e => ?_⟩
  · intro e e' he
    obtain rfl := (B0083.Network.contractEdge_eq_some_iff e e').mp he
    exact (B0083.Network.contractVertex_degreeReductionEnds_inl e').symm
  · intro e he
    exact B0083.Network.contractVertex_degreeReductionEnds_of_none he
  · rw [load_contract Sum.inl (fun e e' => B0083.Network.contractEdge_eq_some_iff e e') C e]
    exact (hload (Sum.inl e)).trans (Nat.mul_le_mul (hcap e) le_rfl)

theorem linearCodingCapacity_degreeReduction_le_of_one_le {N : Network}
    (hcap : ∀ e, 1 ≤ N.cap e) (K : Type*) [Field K] :
    (B0083.Network.degreeReduction N).linearCodingCapacity K ≤ N.linearCodingCapacity K := by
  unfold Network.linearCodingCapacity
  exact iSup₂_le fun k n => iSup₂_le fun hn h =>
    le_iSup₂_of_le k n
      (le_iSup₂_of_le hn (achievesRate_of_degreeReduction_of_one_le hcap h) le_rfl)

theorem fractionalFlowRate_degreeReduction_le_of_one_le {N : Network}
    (hcap : ∀ e, 1 ≤ N.cap e) :
    (B0083.Network.degreeReduction N).fractionalFlowRate ≤ N.fractionalFlowRate := by
  unfold Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun ⟨f, hf⟩ => ?_
  exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le
    ⟨_, B0083.Network.isMulticommodityFlow_contract (M := B0083.Network.degreeReduction N)
      (M' := N) (B0083.Network.contractVertex N) Sum.inl (Equiv.refl _) Sum.inl_injective
      (fun e' => (B0083.Network.contractVertex_degreeReductionEnds_inl e').symm)
      (fun _ he => B0083.Network.contractVertex_degreeReductionEnds_of_not_mem_range he)
      (fun e' => hcap e') (fun _ => rfl) (fun _ => rfl) hf⟩ le_rfl))

end

end P0017Degree
