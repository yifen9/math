module

public import B0123

public section

namespace P0022Degrees

open Filter Topology B0072

theorem thm_E : B0123.Statements.DiscrepancyLowerBound := B0123.R0297

theorem cor_E_criterion (a b : ArithmeticFunction ℂ) (G G' : GammaFactor) (m m' : ℕ)
    (g h : ℂ → ℂ) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hlim : Tendsto (fun x => B0123.primeDiscrepancy a b x / Real.log x) atTop (𝓝 0)) :
    G.degree = G'.degree :=
  B0123.degree_eq_of_tendsto_primeDiscrepancy_div_log a b G G' m m' g h hsa hsb hfa hfb hlim

theorem cor_E_polylog (a b : ArithmeticFunction ℂ) (G G' : GammaFactor) (m m' : ℕ)
    (g h : ℂ → ℂ) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hne : G.degree ≠ G'.degree)
    (hBC : ∃ B C : ℝ, ∀ x : ℝ, 1 ≤ x →
      B0123.primeDiscrepancy a b x ≤ C * (1 + Real.log x) ^ B)
    (c : ℝ) (hc : c < 1 / (128 * max G.degree G'.degree)) :
    ∀ᶠ x in atTop, c * Real.log x ≤ B0123.primeDiscrepancy a b x :=
  B0123.discrepancy_eventually_ge_mul_log a b G G' m m' g h hsa hsb hfa hfb hne hBC c hc

end P0022Degrees
