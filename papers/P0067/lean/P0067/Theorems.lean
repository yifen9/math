module

public import B0187

public section

namespace P0067

open B0187.Statements

universe u v

theorem thm_envelopes : TwoGeneratedEnvelopes := B0187.R0491

theorem thm_envelope_algebra : AlgebraEnvelope := B0187.R0491.1

theorem thm_envelope_ring : RingEnvelope := B0187.R0491.2.1

theorem thm_two_generators_optimal : ∀ (k : Type v) [Field k] (D : Type u) [Ring D]
    [Algebra k D], IsGeneratedAsAlgebra k 1 D →
    ∀ f : Matrix (Fin 2) (Fin 2) k →ₐ[k] D, ¬ Function.Injective f := B0187.R0491.2.2

theorem thm_nonunital : NonUnitalAlgebras := B0187.R0492

theorem thm_unique_rank : UniqueRankExtensions := B0187.R0493

theorem thm_unique_rank_ring : UniqueRankRing := B0187.R0493.1

theorem thm_unique_rank_algebra : UniqueRankAlgebra := B0187.R0493.2

theorem thm_kazhdan : SimpleKazhdanGroups := B0187.R0494

theorem thm_kazhdan_common : CommonEmbedding HasCommonKazhdanGroup := B0187.R0494.1

theorem thm_conjugation_constants : ConjugationConstants := B0187.R0494.{0, 0}.2

theorem thm_commutators : IsometricCommutators := B0187.R0495

end P0067
