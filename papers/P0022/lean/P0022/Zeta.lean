module

public import P0022.Theorems

public section

namespace P0022

open B0072
open scoped ArithmeticFunction.zeta

theorem degree_zeta : Selberg.degree (ζ : ArithmeticFunction ℂ) = 1 := by
  rw [(zeta_continuation.hasDegree zeta_one).eq, zetaGammaFactor_degree]

theorem zeta_ne_one : (ζ : ArithmeticFunction ℂ) ≠ 1 := fun h => by
  have h1 := degree_zeta
  rw [h, degree_one] at h1
  exact zero_ne_one h1

theorem cor_zeta_primitive : IsPrimitive (ζ : ArithmeticFunction ℂ) := by
  refine ⟨selbergClass_zeta, zeta_ne_one, fun b c hb hc h => ?_⟩
  by_cases hb1 : b = 1
  · exact Or.inl hb1
  by_cases hc1 : c = 1
  · exact Or.inr hc1
  exfalso
  have hd := Selberg.degree_add b c hb.member hc.member
  rw [← h, degree_zeta] at hd
  have h1 := Selberg.degree_gap b hb.member hb1
  have h2 := Selberg.degree_gap c hc.member hc1
  linarith

theorem cor_order_zeta_eq_zero {ρ : ℂ} (h : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta ρ = 0 ↔ riemannZeta ρ ≠ 0 := by
  constructor
  · intro h0 hz
    have h1 := one_le_analyticOrderNatAt_riemannZeta h hz
    omega
  · intro hz
    have h0 : analyticOrderAt riemannZeta ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hz)
    rw [analyticOrderNatAt, h0, ENat.toNat_zero]

end P0022
