module

public import B0021.Statements.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace P0005

open B0021.Statements

universe u v

theorem rate_le_of_monotone {K : Type v} [CommSemiring K]
    (f : (ι : Type u) → [Fintype ι] → Tensor ι K → ℝ)
    (mono : ∀ (ι κ : Type u) [Fintype ι] [Fintype κ] (S : Tensor ι K) (T : Tensor κ K),
      Restricts S T → f κ T ≤ f ι S)
    (mult : ∀ (ι : Type u) [Fintype ι] (S : Tensor ι K) (m : ℕ),
      f (Fin m → ι) (tensorPower S m) = f ι S ^ m)
    {ι κ : Type u} [Fintype ι] [Fintype κ] (S : Tensor ι K) (T : Tensor κ K)
    (_hS : 0 < f ι S) (hT : 1 < f κ T) :
    conversionRate S T ≤ ENNReal.ofReal (Real.log (f ι S) / Real.log (f κ T)) := by
  unfold conversionRate
  refine iSup_le fun m => iSup_le fun h => iSup_le fun hm => iSup_le fun hr => ?_
  have key := mono _ _ _ _ hr
  rw [mult, mult] at key
  have hlog : (h : ℝ) * Real.log (f κ T) ≤ m * Real.log (f ι S) := by
    have := Real.log_le_log (pow_pos (by linarith) h) key
    rwa [Real.log_pow, Real.log_pow] at this
  have hT' : 0 < Real.log (f κ T) := Real.log_pos hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← ENNReal.ofReal_natCast h, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_div_of_pos hm']
  exact ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ hm' hT').mpr
    (by linarith [mul_comm (m : ℝ) (Real.log (f ι S))]))

end P0005
