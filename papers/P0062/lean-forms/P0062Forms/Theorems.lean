module

public import B0179

public section

namespace P0062Forms

open B0179

universe u

theorem thm_validity_undecidable : Statements.RegularValidityUndecidable.{u} := R0458

theorem thm_optimal_ratio : Statements.RegularOptimalRatio.{u} := R0459

theorem thm_optimal_ratio_exists : ∀ α : ℝ, 0 ≤ α → RankProfile.UpperSemicomputable α →
    ∃ N, RankProfile.OptimalRatioAt.{u} α N :=
  thm_optimal_ratio.1

theorem thm_optimal_ratio_rational : ∀ p q : ℕ, 0 < q →
    IsLeast {N | RankProfile.OptimalRatioAt.{u} ((p : ℝ) / q) N} 1 :=
  thm_optimal_ratio.2

end P0062Forms
