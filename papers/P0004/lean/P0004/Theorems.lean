import B0014.Verify

namespace P0004

theorem thm_lower : B0014.Statements.FixedWidthSeparation := B0014.R0045

theorem thm_upper : B0014.Statements.WidthFactorsShort := B0014.WidthFactorsShort_holds

theorem thm_shared : B0014.Statements.SharedProductsBound := B0014.R0046

theorem prop_unsat : B0014.Statements.RandomUnsatisfiable := B0014.RandomUnsatisfiable_holds

theorem prop_complete : B0014.Statements.LinearFactorsComplete :=
  B0014.LinearFactorsComplete_holds

end P0004
