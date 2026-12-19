import B0004.Verify

namespace P0008

theorem thm_search : B0004.Statements.SmallBiasSearch := B0004.R0015

theorem thm_sat : B0004.Statements.SmallBiasHardness := B0004.R0012

theorem thm_clique : B0004.Statements.CliqueToLogBias := B0004.R0013

theorem thm_slow : B0004.Statements.CliqueToSlowBias := B0004.R0014

theorem thm_vector : B0004.Statements.VectorToSparse := B0004.R0016

theorem prop_compiler : B0004.Statements.CompilerCSP := B0004.CompilerCSP_holds

theorem prop_daexc : B0004.Statements.CompilerExceptions := B0004.CompilerExceptions_holds

end P0008
