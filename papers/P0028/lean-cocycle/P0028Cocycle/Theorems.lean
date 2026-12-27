module

public import B0108

public section

namespace P0028Cocycle

open B0039 B0108

theorem thm_reduction : B0108.Statements.CocycleReduction := B0108.R0251

theorem thm_entropy : B0108.Statements.CocycleEntropyBound := B0108.R0252

theorem thm_reduction_possibly_empty_iff : CocycleReductionPossiblyEmpty ↔
    ∀ (Γ : Type) [Group Γ] (S : Finset Γ),
      Subgroup.closure (S : Set Γ) = ⊤ → HadamardFixedPointProperty Γ → Finite Γ :=
  B0108.cocycleReductionPossiblyEmpty_iff_finite

theorem thm_signed_budget_iff : CocycleEntropyBoundSignedHS ↔ ¬ NoHadamardExpanders :=
  B0108.cocycleEntropyBoundSignedHS_iff_not_noHadamardExpanders

end P0028Cocycle
