module

public import B0188

@[expose] public section

namespace P0065Elementary

open B0176 B0183 B0188

universe v u w z

theorem thm_rank_approximation : B0188.Statements.RankApproximation.{v, u, w, z} :=
  B0188.R0496

theorem thm_field_approximation : B0188.Statements.FieldApproximation.{v, u, w, z} :=
  B0188.R0497

theorem thm_elementary_divisor_approximation :
    B0188.Statements.ElementaryDivisorApproximation.{v, u, w} := B0188.R0498

theorem thm_compact_transfer : B0188.Statements.CompactTransfer.{v, u, z} := B0188.R0499

end P0065Elementary
