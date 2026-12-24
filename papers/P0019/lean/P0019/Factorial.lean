module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section

namespace P0019

theorem pow_self_le_three_pow_mul_factorial (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : (r : ℝ) ^ r / r.factorial ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
  rw [div_le_iff₀ hf] at h1
  have h2 : Real.exp r ≤ 3 ^ r := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) r
  have h3 : (r : ℝ) ^ r ≤ 3 ^ r * r.factorial :=
    h1.trans (mul_le_mul_of_nonneg_right h2 hf.le)
  exact_mod_cast h3

theorem log_factorial_ge (r : ℕ) (hr : 0 < r) :
    r * Real.log r - r * Real.log 3 ≤ Real.log r.factorial := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h : (r : ℝ) ^ r ≤ 3 ^ r * r.factorial := by
    exact_mod_cast pow_self_le_three_pow_mul_factorial r
  have h1 := Real.log_le_log (pow_pos hr0 r) h
  rw [Real.log_pow, Real.log_mul (pow_pos (by norm_num) r).ne'
    (by exact_mod_cast (Nat.factorial_pos r).ne'), Real.log_pow] at h1
  linarith

end P0019
