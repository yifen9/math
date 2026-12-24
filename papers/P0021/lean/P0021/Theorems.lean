module

public import B0080

public section

namespace P0021

open B0080.Statements

theorem thm_embedding : KazhdanEmbedding := B0080.R0179

theorem thm_rank : RankDependsOnChain := B0080.R0180

theorem thm_cayley : CayleyRankDependence := B0080.R0181

theorem thm_lueck (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    ∃ (r a b : ℕ) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra k (FreeGroup (Fin r)))),
      Lueck.IsCounterexample p M := by
  have : CharP k (Lueck.Setting.ofPrime p).p := inferInstanceAs (CharP k p)
  exact (Lueck.Setting.ofPrime p).exists_counterexample k

end P0021
