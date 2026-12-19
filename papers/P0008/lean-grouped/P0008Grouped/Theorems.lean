import B0024.Verify

namespace P0008Grouped

open B0004.Statements B0024.Statements

theorem prop_grouped (H : SAT3) (b : ℕ) (hb : 1 ≤ b) :
    (reduceGrouped H b).Exact3 ∧ ((reduceGrouped H b).Sat ↔ H.Sat) ∧
      ((reduceGrouped H b).card : ℝ) * (reduceGrouped H b).beta ≤ 1024 * ((b : ℝ) + 1) ∧
      (reduceGrouped H b).card ≤ 1024 * (b + 1) * 2 ^ (6 * groupSize H.clauses.length b) :=
  B0024.R0064 H b hb

theorem prop_grouped_system (H : SAT3) (b : ℕ) (hb : 1 ≤ b) : (groupCSP H b).Sat ↔ H.Sat :=
  B0024.groupCSP_sat H b hb

end P0008Grouped
