module

public import B0135

public section

namespace P0046

open B0135 MeasureTheory

theorem thm_main : Statements.CoinductionEntropy := B0135.R0331

theorem thm_partition :
    ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G),
      IsResidualChain c → ⨅ j, (H ⊔ c j) = H → H.index = 0 →
      ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] [MulAction H Z]
        (μ : Measure Z) [IsProbabilityMeasure μ],
        (∀ h : H, Measurable (h • · : Z → Z)) → (∀ h : H, μ.map (h • ·) = μ) →
        partitionEntropy (Γ := G) (fun j => G ⧸ c j) (coinducedSpaceMeasure H μ) =
          partitionEntropy (Γ := H) (fun j => G ⧸ c j) μ :=
  by intro G _ _ H c hc hH hind; exact (thm_main G H c hc hH hind).1

theorem thm_symbolic :
    ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (c : ℕ → Subgroup G),
      IsResidualChain c → ⨅ j, (H ⊔ c j) = H → H.index = 0 →
      ∀ (A A' : Type) [Fintype A] [DecidableEq A] [Nonempty A] [TopologicalSpace A]
        [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A] (X : Set (H → A))
        (μ : Measure (H → A)) [IsProbabilityMeasure μ] (q : A → A'),
        IsClosed X → (∀ h : H, shift h '' X ⊆ X) → IsShiftInvariant μ →
        topEntropy (coinducedShift H X) c = topEntropyOn (Γ := H) (fun j => G ⧸ c j) X ∧
        topEntropyOn (Γ := H) (fun j => G ⧸ c j) X = topEntropy X (fun j => (c j).subgroupOf H) ∧
        relMeasureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) q =
          relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ∧
        relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q ≤
          relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ∧
        (IsShiftErgodic μ → relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q =
          relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q) :=
  by intro G _ _ H c hc hH hind; exact (thm_main G H c hc hH hind).2

end P0046
