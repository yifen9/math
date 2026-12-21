module

public import B0031

public section

namespace P0009

open B0031 B0031.Statements Complex Matrix
open scoped ComplexOrder

theorem thm_main : B0031.Statements.NoSimultaneousSmoothing := B0031.R0072

theorem lem_overlap {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hAB : (marginal cutAB σ * marginal cutAB σ).trace.re ≤ Real.exp (-(n * rate)))
    (hAC : (marginal cutAC σ * marginal cutAC σ).trace.re ≤ Real.exp (-(n * rate))) :
    (ovl n σ 0).re ≤ Real.exp (-(n : ℝ) / 2000000) := overlap_bound hσ htr hAB hAC

theorem lem_purity {T₁ : Type*} [Fintype T₁] [DecidableEq T₁] {N : Matrix T₁ T₁ ℂ}
    (hN : N.PosSemidef) (l : ℝ) (h : (l • (1 : Matrix T₁ T₁ ℂ) - N).PosSemidef) :
    (N * N).trace.re ≤ l * N.trace.re := purity_le hN l h

theorem lem_marg_psd {V T₁ T₂ : Type*} [Fintype V] [Fintype T₂] (e : T₁ × T₂ ≃ V)
    {σ : Matrix V V ℂ} (hσ : σ.PosSemidef) :
    (margOf e σ).PosSemidef := margOf_posSemidef e hσ

theorem lem_marg_trace {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [Fintype T₂]
    (e : T₁ × T₂ ≃ V) (σ : Matrix V V ℂ) :
    (margOf e σ).trace = σ.trace := trace_margOf e σ

theorem lem_analytic (n : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2))
    (hquarter : ∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * (1 / 1000) / 4))
    (haxis : ∀ t : ℝ, 15 ≤ Real.exp (-4 * Real.pi * t) → Real.exp (-4 * Real.pi * t) ≤ 65537 →
      ‖f (t * I)‖ ≤ Real.exp (-(n * (9 / 1000)))) :
    ‖f 0‖ ≤ Real.exp (-(n : ℝ) / 4000000) := analytic_core n f hf hgrowth hquarter haxis

theorem lem_strip (n : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2))
    (hquarter : ∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * (1 / 1000) / 4))
    (haxis : ∀ t : ℝ, 15 ≤ Real.exp (-4 * Real.pi * t) → Real.exp (-4 * Real.pi * t) ≤ 65537 →
      ‖f (t * I)‖ ≤ Real.exp (-(n * (9 / 1000))))
    (z : ℂ) (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1 / 4) :
    ‖f z‖ ≤ Real.exp (n * (1 / 1000 * z.re - 9 / 1000 / Real.pi * arg (mob z) +
      9 / 1000 * (1 / 1000000) / Real.pi)) := strip_bound n f hf hgrowth hquarter haxis z h₀ h₁

theorem lem_disc (n : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2))
    (hS : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 4 →
      ‖f z‖ ≤ Real.exp (n * (1 / 1000 * z.re - 9 / 1000 / Real.pi * arg (mob z) +
        9 / 1000 * (1 / 1000000) / Real.pi))) :
    ‖f 0‖ ≤ Real.exp (n * (-(63 / 200000000) + 9 / 1000 * (1 / 1000000) / Real.pi)) :=
  disc_bound n f hf hgrowth hS

theorem lem_growth {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ} (hσ : σ.PosSemidef)
    (htr : σ.trace.re ≤ 1) (z : ℂ) :
    ‖ovl n σ z‖ ≤
      Real.sqrt (ovl n σ 0).re * Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) :=
  norm_ovl_le_growth hσ htr z

theorem lem_quarter {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ} (hσ : σ.PosSemidef)
    (hAB : (marginal cutAB σ * marginal cutAB σ).trace.re ≤ Real.exp (-(n * rate)))
    (y : ℝ) :
    ‖ovl n σ (1 / 4 + y * I)‖ ≤
      Real.sqrt (ovl n σ 0).re * Real.exp (n * (1 / 1000) / 4) :=
  norm_ovl_quarter_le hσ hAB y

theorem lem_axis {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ} (hσ : σ.PosSemidef)
    (hAC : (marginal cutAC σ * marginal cutAC σ).trace.re ≤ Real.exp (-(n * rate)))
    (t : ℝ) (h₁ : 15 ≤ Real.exp (-4 * Real.pi * t))
    (h₂ : Real.exp (-4 * Real.pi * t) ≤ 65537) :
    ‖ovl n σ (t * I)‖ ≤ Real.sqrt (ovl n σ 0).re * Real.exp (-(n * (9 / 1000))) :=
  norm_ovl_axis_le hσ hAC t h₁ h₂

theorem num_log3 : Real.log 3 ^ 2 / 4 ≤ 31 / 100 := log3_sq_le

theorem num_eps : 9 / 1000 * (1 / 1000000) / Real.pi < 3 / 1000000000 := eps_lt

theorem num_slope : (9 : ℝ) / 4000 ≤ 4 * (9 / 1000) * 65520 * (1 - 4 * Real.pi / 500) *
    (1 - (4 * Real.pi / 500) ^ 2 / 6) /
    ((15 + 8 * Real.pi / 500 + 1 / 1000000) * (65535 + 8 * Real.pi / 500 + 1 / 1000000)) :=
  arg_mob_slope_ge

theorem num_disc_exponent :
    (1 : ℝ) / 4000000 ≤ 63 / 200000000 - 9 / 1000 * (1 / 1000000) / Real.pi :=
  disc_exponent_ge

end P0009
