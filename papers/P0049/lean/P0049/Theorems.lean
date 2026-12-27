module

public import B0155

@[expose] public section

namespace P0049

open B0155 B0155.Statements

theorem thm_cycle : CycleFourCounterexample := B0155.R0377

theorem thm_prism : PrismCounterexample := B0155.R0378

theorem thm_exclusion : InterchangeVersusExclusion := B0155.R0379

theorem thm_cycle_closed : ∀ t : ℝ, Real.log 3 / 2 ≤ t →
    worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t =
      7 / 6 * Real.exp (-2 * t) - Real.exp (-2 * t) ^ 2 / 4 - Real.exp (-2 * t) ^ 3 / 6
        - Real.exp (-2 * t) ^ 4 / 24 ∧
    worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t =
      (280 * Real.exp (-2 * t) + 140 * Real.exp (-2 * t) ^ 2 - 280 * Real.exp (-2 * t) ^ 3
        - 210 * Real.exp (-2 * t) ^ 4 + 168 * Real.exp (-2 * t) ^ 5
        + 140 * Real.exp (-2 * t) ^ 6 - 40 * Real.exp (-2 * t) ^ 7
        - 35 * Real.exp (-2 * t) ^ 8) / 256 :=
  thm_cycle.1.1

theorem thm_cycle_tail : ∀ t : ℝ, Real.log 10 / 2 ≤ t →
    worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t <
      worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t :=
  thm_cycle.1.2.1

theorem thm_cycle_mixing : ∀ ε : ℝ, 0 < ε → ε < 27359 / 240000 →
    mixingTime (generator (independentWalksRates 4 cycleFourRates)) ε <
      mixingTime (generator (interchangeRates 4 cycleFourRates)) ε :=
  thm_cycle.1.2.2.1

theorem thm_cycle_three : ∀ t : ℝ, Real.log 3 / 2 ≤ t →
    worstCaseDistance (generator (interchangeRates 3 cycleFourRates)) t =
      worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t ∧
    worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t =
      (60 * Real.exp (-2 * t) + 30 * Real.exp (-2 * t) ^ 2 - 40 * Real.exp (-2 * t) ^ 3
        - 30 * Real.exp (-2 * t) ^ 4 + 12 * Real.exp (-2 * t) ^ 5
        + 10 * Real.exp (-2 * t) ^ 6) / 64 ∧
    worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t <
      worstCaseDistance (generator (interchangeRates 3 cycleFourRates)) t :=
  thm_cycle.1.2.2.2.1

theorem thm_cycle_three_mixing : ∀ ε : ℝ, 0 < ε → ε < 689 / 1944 →
    mixingTime (generator (independentWalksRates 3 cycleFourRates)) ε <
      mixingTime (generator (interchangeRates 3 cycleFourRates)) ε :=
  thm_cycle.1.2.2.2.2

theorem thm_small : ∀ (n : ℕ), 2 ≤ n → n ≤ 3 → ∀ G : SimpleGraph (Fin n), G.Connected →
    (∀ t : ℝ, 0 ≤ t → worstCaseDistance (generator (interchangeRates n (unitRates G))) t <
      worstCaseDistance (generator (independentWalksRates n (unitRates G))) t) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      mixingTime (generator (interchangeRates n (unitRates G))) ε ≤
        mixingTime (generator (independentWalksRates n (unitRates G))) ε :=
  thm_cycle.2

theorem thm_prism_tail : ∀ t : ℝ, 7 / 2 ≤ t →
    worstCaseDistance (generator (independentWalksRates 6 prismRates)) t <
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t :=
  thm_prism.2.2.1

theorem thm_prism_bounds : ∀ t : ℝ, 0 ≤ t →
    |worstCaseDistance (generator (independentWalksRates 6 prismRates)) t
        - 15 / 16 * Real.exp (-2 * t)| ≤ 108 * Real.exp (-3 * t) ∧
    Real.exp (-2 * t) - 1 / 2 * Real.exp (-(7 - Real.sqrt 13) * t) ≤
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t ∧
    worstCaseDistance (generator (interchangeRates 6 prismRates)) t ≤
      Real.exp (-2 * t) + 14 * Real.exp (-5 / 2 * t) :=
  thm_prism.2.2.2.2.1

theorem thm_prism_five : ∀ t : ℝ, 0 ≤ t →
    worstCaseDistance (generator (interchangeRates 5 prismRates)) t =
      worstCaseDistance (generator (interchangeRates 6 prismRates)) t ∧
    |worstCaseDistance (generator (independentWalksRates 5 prismRates)) t
        - 15 / 16 * Real.exp (-2 * t)| ≤ 108 * Real.exp (-3 * t) :=
  thm_prism.2.2.2.2.2.1

theorem thm_prism_five_tail : ∀ t : ℝ, 7 / 2 ≤ t →
    worstCaseDistance (generator (independentWalksRates 5 prismRates)) t <
      worstCaseDistance (generator (interchangeRates 5 prismRates)) t :=
  thm_prism.2.2.2.2.2.2.1

theorem thm_prism_mixing : ∀ ε : ℝ, 0 < ε → ε ≤ 99 / 100 * Real.exp (-7) →
    mixingTime (generator (independentWalksRates 6 prismRates)) ε <
      mixingTime (generator (interchangeRates 6 prismRates)) ε :=
  thm_prism.2.2.2.1

theorem thm_prism_five_mixing : ∀ ε : ℝ, 0 < ε → ε ≤ 99 / 100 * Real.exp (-7) →
    mixingTime (generator (independentWalksRates 5 prismRates)) ε <
      mixingTime (generator (interchangeRates 5 prismRates)) ε :=
  thm_prism.2.2.2.2.2.2.2

end P0049
