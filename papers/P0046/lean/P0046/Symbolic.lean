module

public import P0046.Theorems

@[expose] public section

namespace P0046

open B0135 MeasureTheory Filter

noncomputable section

theorem cor_top_coinduced {G : Type*} [Group G] (H : Subgroup G) {c : ℕ → Subgroup G}
    (hc : ∀ j, (c j).FiniteIndex) {A : Type*} [Finite A] (X : Set (H → A))
    (hX : ∀ h : H, shift h '' X ⊆ X) :
    topEntropy (coinducedShift H X) c = topEntropyOn (Γ := H) (fun j => G ⧸ c j) X :=
  topEntropy_coinducedShift hc hX

theorem cor_top_subgroupOf {G : Type*} [Group G] (H : Subgroup G) {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) {A : Type*} [Fintype A] [Nonempty A] (X : Set (H → A)) :
    topEntropyOn (Γ := H) (fun j => G ⧸ c j) X = topEntropy X (fun j => (c j).subgroupOf H) :=
  topEntropyOn_eq_topEntropy_subgroupOf H hc X

theorem cor_top_end_to_end {G : Type*} [Group G] (H : Subgroup G) {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) {A : Type*} [Fintype A] [Nonempty A] (X : Set (H → A))
    (hX : ∀ h : H, shift h '' X ⊆ X) :
    topEntropy (coinducedShift H X) c = topEntropy X (fun j => (c j).subgroupOf H) :=
  (topEntropy_coinducedShift hc.2.1 hX).trans (topEntropyOn_eq_topEntropy_subgroupOf H hc X)

theorem cor_measure_coinduced_le {G : Type*} [Group G] (H : Subgroup G) {c : ℕ → Subgroup G}
    (hc : ∀ j, (c j).FiniteIndex) {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure (H → A)) [IsProbabilityMeasure μ]
    (hμ : IsShiftInvariant μ) {A' : Type*} (q : A → A') :
    relMeasureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) q ≤
      relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q :=
  relMeasureEntropyOn_coinducedShiftMeasure_le hc μ hμ q

theorem cor_measure_le {G : Type*} [Group G] (H : Subgroup G) {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H) (hind : H.index = 0) {A : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (H → A)) [IsProbabilityMeasure μ] {A' : Type*} (q : A → A') :
    relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q ≤
      relMeasureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) q :=
  (relMeasureEntropyOn_subgroupOf_le H hc μ q).trans
    (relMeasureEntropyOn_le_coinducedShiftMeasure hc hH hind μ q)

theorem cor_measure_ergodic {G : Type*} [Group G] [Countable G] (H : Subgroup G)
    {c : ℕ → Subgroup G} (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H)
    (hind : H.index = 0) {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure (H → A)) [IsProbabilityMeasure μ]
    (hμ : IsShiftInvariant μ) (herg : IsShiftErgodic μ) {A' : Type*} (q : A → A') :
    relMeasureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) q =
      relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q :=
  (le_antisymm (relMeasureEntropyOn_coinducedShiftMeasure_le hc.2.1 μ hμ q)
      (relMeasureEntropyOn_le_coinducedShiftMeasure hc hH hind μ q)).trans
    (le_antisymm (relMeasureEntropyOn_le_subgroupOf_of_ergodic hc μ hμ herg q)
      (relMeasureEntropyOn_subgroupOf_le H hc μ q))

def measureEntropyOn {Γ A : Type*} [Group Γ] [MeasurableSpace A] (V : ℕ → Type*)
    [∀ j, MulAction Γ (V j)] (μ : Measure (Γ → A)) : EReal :=
  ⨅ (W : Finset Γ) (ε : ℝ) (_ : 0 < ε), limsup (fun j =>
    logCard (measureMicrostatesOn (V j) μ W ε).ncard / (Nat.card (V j) : EReal)) atTop

theorem measureEntropyOn_eq_relMeasureEntropyOn {Γ A : Type*} [Group Γ] [MeasurableSpace A]
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (μ : Measure (Γ → A)) :
    measureEntropyOn V μ = relMeasureEntropyOn V μ (id : A → A) := by
  rw [relMeasureEntropyOn_eq]
  simp only [measureEntropyOn, Function.id_comp, Set.image_id']

theorem cor_bowen {G : Type*} [Group G] [Countable G] (H : Subgroup G) {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) (hH : ⨅ j, (H ⊔ c j) = H) (hind : H.index = 0) {A : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (H → A)) [IsProbabilityMeasure μ] (hμ : IsShiftInvariant μ) :
    measureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) =
        measureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ ∧
      measureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ ≤
        measureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ ∧
      measureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ ≤
        measureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) ∧
      (IsShiftErgodic μ →
        measureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ =
          measureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ ∧
        measureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) =
          measureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ) := by
  simp only [measureEntropyOn_eq_relMeasureEntropyOn]
  refine ⟨le_antisymm (relMeasureEntropyOn_coinducedShiftMeasure_le hc.2.1 μ hμ id)
      (relMeasureEntropyOn_le_coinducedShiftMeasure hc hH hind μ id),
    relMeasureEntropyOn_subgroupOf_le H hc μ id, cor_measure_le H hc hH hind μ id,
    fun herg => ⟨le_antisymm (relMeasureEntropyOn_le_subgroupOf_of_ergodic hc μ hμ herg id)
      (relMeasureEntropyOn_subgroupOf_le H hc μ id), cor_measure_ergodic H hc hH hind μ hμ herg id⟩⟩

end

end P0046
