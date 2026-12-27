module

public import B0142

public section

namespace P0047

open Filter Set
open scoped Topology

theorem tendsto_one_of_bounds {f : ℝ → ℝ}
    (h : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ ε in 𝓝[>] 0, 1 - η ≤ f ε ∧ f ε ≤ 1 + η) :
    Tendsto f (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [h (min (1 / 2) ((1 - a) / 2)) (lt_min (by norm_num) (by linarith))
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num))] with ε hε
    have h1 := hε.1
    have h2 := min_le_right (1 / 2 : ℝ) ((1 - a) / 2)
    linarith
  · filter_upwards [h (min (1 / 2) ((b - 1) / 2)) (lt_min (by norm_num) (by linarith))
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num))] with ε hε
    have h1 := hε.2
    have h2 := min_le_right (1 / 2 : ℝ) ((b - 1) / 2)
    linarith

end P0047
