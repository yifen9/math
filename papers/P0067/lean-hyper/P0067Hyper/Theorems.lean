module

public import B0191

public section

namespace P0067Hyper

open B0187.Statements B0191.Statements

universe u v w

theorem thm_elementaryObstruction : ElementaryGroupObstruction.{v,w} := B0191.R0510.{v,w}

theorem thm_nonhyperlinearTargets : CommonEmbedding.{u,w} HasNonhyperlinearEmbeddings :=
  B0191.R0511.{u,0,w}.1

theorem thm_weightedResolvent : WeightedResolventEstimates := B0191.R0512

theorem thm_unitaryApproximation : UnitaryApproximation := B0191.R0513

theorem thm_resolventTrace : ResolventTraceIdentity.{u} := B0191.R0514.{u}

end P0067Hyper
