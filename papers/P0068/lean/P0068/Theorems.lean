module

public import B0189
public import B0177.Realization.Field

public section

namespace P0068

open B0189.Statements B0177

universe u v

theorem thm_capacityGap : CapacityGap := B0189.R0500

theorem thm_strictSpectrumInclusion : StrictSpectrumInclusion := B0189.R0501

theorem thm_oneShotSeparation : OneShotSeparation := B0189.R0502

theorem thm_relativeCapacityFormula : RelativeCapacityFormula := B0189.R0506

theorem thm_algebraRankRegular : Criteria.AlgebraRankRegular.{u, v} := algebraRankRegular

end P0068
