module

public import B0038.Verify

@[expose] public section

namespace P0060

universe u

def PairRankStability : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (k : Type u) [Field k] (n : ℕ) (A B : Matrix (Fin n) (Fin n) k),
      ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ A' B' : Matrix (Fin n) (Fin n) k, A' * B' = B' * A' ∧
          ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n ∧
          (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B')

theorem pairRankStability : PairRankStability.{u} := B0038.R0087

end P0060
