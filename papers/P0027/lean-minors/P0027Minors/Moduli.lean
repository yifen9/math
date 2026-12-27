module

public import P0027Minors.Theorems

@[expose] public section

namespace P0027Minors

open B0062.Statements

universe v

theorem cor_composite (l : ℕ) (hl : 2 ≤ l) :
    (B0139.Statements.elementaryGenerators (ZMod l)).Finite ∧
      Subgroup.closure (B0139.Statements.elementaryGenerators (ZMod l)) = ⊤ ∧
      B0139.Statements.RankModelsNeedManyMinors.{0, v} (EL 4 (MonoidAlgebra (ZMod l) V))
        (B0139.Statements.elementaryGenerators (ZMod l)) := by
  have : Fact (1 < l) := ⟨hl⟩
  have : NeZero l := ⟨by omega⟩
  have hR : ∀ c : ZMod l, ∃ z : ℤ, (z : ZMod l) = c := fun c => ZMod.intCast_surjective c
  have hns : ¬ IsSofic (EL 4 (MonoidAlgebra (ZMod l) V)) :=
    B0062.not_isSofic (B0062.isFinitelyGeneratedRing_zmod l U B0062.fg_U)
  exact ⟨B0139.elementaryGenerators_finite _, B0139.closure_elementaryGenerators _ hR,
    thm_obstruction _ _ (B0139.elementaryGenerators_finite _)
      (B0139.closure_elementaryGenerators _ hR) hns⟩

end P0027Minors
