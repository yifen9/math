module

public import B0126

public section

namespace P0017Scalar

universe u

theorem thm_scalar_realization : B0126.Statements.ScalarRealization.{u} :=
  B0126.R0302

theorem thm_scalar_separation_degree_three : B0126.Statements.ScalarSeparationDegreeThree.{u} :=
  B0126.R0301

theorem thm_first_primes_scalar : B0126.Statements.FirstPrimesScalarDegreeThree.{u} :=
  B0126.R0303

theorem thm_round_capacity : B0126.Statements.RoundCapacity.{u} :=
  B0126.R0304

theorem thm_log_ratio : B0126.Statements.SeparationLogRatio.{u} :=
  B0126.R0305

theorem thm_flow_le_capacity (N : B0073.Network) (F : Type u) [Field F] :
    N.fractionalFlowRate ≤ N.linearCodingCapacity F :=
  B0126.Network.fractionalFlowRate_le_linearCodingCapacity N F

end P0017Scalar
