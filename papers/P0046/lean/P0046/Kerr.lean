module

public import P0046.Theorems

@[expose] public section

namespace P0046

open B0135 MeasureTheory

def IsActionErgodic (Γ : Type*) {Z : Type*} [Group Γ] [MulAction Γ Z] [MeasurableSpace Z]
    (μ : Measure Z) : Prop :=
  ∀ E : Set Z, MeasurableSet E → (∀ g : Γ, (g • ·) ⁻¹' E = E) → μ E = 0 ∨ μ E = 1

theorem isShiftErgodic_map_partitionName {Γ Z : Type*} [Group Γ] [MulAction Γ Z]
    [MeasurableSpace Z] (hact : ∀ g : Γ, Measurable (g • · : Z → Z)) (μ : Measure Z)
    (herg : IsActionErgodic Γ μ) (α : FinitePartition Z) :
    IsShiftErgodic (μ.map (partitionName (Γ := Γ) α)) := by
  intro E hE hinv
  rw [Measure.map_apply (measurable_partitionName hact α) hE]
  refine herg _ (measurable_partitionName hact α hE) fun g => ?_
  ext x
  show partitionName (Γ := Γ) α (g • x) ∈ E ↔ partitionName (Γ := Γ) α x ∈ E
  rw [partitionName_smul, ← Set.mem_preimage (f := shift g) (s := E), hinv g]

theorem partitionEntropy_subgroupOf_le {G : Type*} [Group G] (H : Subgroup G) {Z : Type*}
    [MeasurableSpace Z] [MulAction H Z] (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (μ : Measure Z) [IsProbabilityMeasure μ] {c : ℕ → Subgroup G} (hc : IsResidualChain c) :
    partitionEntropy (Γ := H) (fun j => H ⧸ (c j).subgroupOf H) μ ≤
      partitionEntropy (Γ := H) (fun j => G ⧸ c j) μ := by
  have hfin : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hc.2.1 j
    infer_instance
  have hfin' : ∀ j, Finite (H ⧸ (c j).subgroupOf H) := fun j => by
    have := hc.1 j
    have := hc.2.1 j
    exact finite_quotient_subgroupOf H (c j)
  have hne : ∀ j, Nonempty (G ⧸ c j) := fun _ => inferInstance
  have hne' : ∀ j, Nonempty (H ⧸ (c j).subgroupOf H) := fun _ => inferInstance
  unfold partitionEntropy
  refine iSup_mono fun ξ => iInf_mono fun α => iInf_mono fun f => iInf_mono fun _ => ?_
  rw [relPartitionEntropy_eq_relMeasureEntropyOn hact (fun j => H ⧸ (c j).subgroupOf H),
    relPartitionEntropy_eq_relMeasureEntropyOn hact (fun j => G ⧸ c j)]
  exact relMeasureEntropyOn_subgroupOf_le H hc _ f

theorem partitionEntropy_le_subgroupOf_of_ergodic {G : Type*} [Group G] [Countable G]
    (H : Subgroup G) {Z : Type*} [MeasurableSpace Z] [MulAction H Z]
    (hact : ∀ h : H, Measurable (h • · : Z → Z)) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hμ : ∀ h : H, μ.map (h • ·) = μ) (herg : IsActionErgodic H μ) {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) :
    partitionEntropy (Γ := H) (fun j => G ⧸ c j) μ ≤
      partitionEntropy (Γ := H) (fun j => H ⧸ (c j).subgroupOf H) μ := by
  have hfin : ∀ j, Finite (G ⧸ c j) := fun j => by
    have := hc.2.1 j
    infer_instance
  have hfin' : ∀ j, Finite (H ⧸ (c j).subgroupOf H) := fun j => by
    have := hc.1 j
    have := hc.2.1 j
    exact finite_quotient_subgroupOf H (c j)
  have hne : ∀ j, Nonempty (G ⧸ c j) := fun _ => inferInstance
  have hne' : ∀ j, Nonempty (H ⧸ (c j).subgroupOf H) := fun _ => inferInstance
  obtain ⟨z₀⟩ := B0135.nonempty_of_isProbabilityMeasure μ
  unfold partitionEntropy
  refine iSup_mono fun ξ => iInf_mono fun α => iInf_mono fun f => iInf_mono fun _ => ?_
  have : Nonempty α.ι := ⟨α.cell z₀⟩
  rw [relPartitionEntropy_eq_relMeasureEntropyOn hact (fun j => G ⧸ c j),
    relPartitionEntropy_eq_relMeasureEntropyOn hact (fun j => H ⧸ (c j).subgroupOf H)]
  exact relMeasureEntropyOn_le_subgroupOf_of_ergodic hc _
    (isShiftInvariant_map_partitionName hact μ hμ α)
    (isShiftErgodic_map_partitionName hact μ herg α) f

theorem cor_kerr_le (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G)
    (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H) (hind : H.index = 0) (Z : Type)
    [MeasurableSpace Z] [StandardBorelSpace Z] [MulAction H Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (hμ : ∀ h : H, μ.map (h • ·) = μ) :
    partitionEntropy (Γ := H) (fun j => H ⧸ (c j).subgroupOf H) μ ≤
      partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) :=
  (partitionEntropy_subgroupOf_le H hact μ hc).trans
    (thm_partition G H c hc hH hind Z μ hact hμ).ge

theorem cor_kerr_ergodic (G : Type) [Group G] [Countable G] (H : Subgroup G)
    (c : ℕ → Subgroup G) (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H)
    (hind : H.index = 0) (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] [MulAction H Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (hact : ∀ h : H, Measurable (h • · : Z → Z))
    (hμ : ∀ h : H, μ.map (h • ·) = μ) (herg : IsActionErgodic H μ) :
    partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) =
      partitionEntropy (Γ := H) (fun j => H ⧸ (c j).subgroupOf H) μ :=
  (thm_partition G H c hc hH hind Z μ hact hμ).trans
    (le_antisymm (partitionEntropy_le_subgroupOf_of_ergodic H hact μ hμ herg hc)
      (partitionEntropy_subgroupOf_le H hact μ hc))

end P0046
