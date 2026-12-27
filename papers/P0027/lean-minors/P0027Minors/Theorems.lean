module

public import B0139.Verify

public section

namespace P0027Minors

universe u v

open B0139.Statements

theorem thm_main : RankModelsManyMinorsAtGenerators.{u, v} := B0139.R0340

theorem thm_obstruction : ∀ (G : Type u) [Group G] (S : Set G), S.Finite →
    Subgroup.closure S = ⊤ → ¬ B0062.Statements.IsSofic G →
      RankModelsNeedManyMinors.{u, v} G S :=
  thm_main.1

theorem thm_generators : B0139.ElementaryGeneratorsManyMinors.{v} :=
  (thm_main : RankModelsManyMinorsAtGenerators.{0, v}).2

end P0027Minors
