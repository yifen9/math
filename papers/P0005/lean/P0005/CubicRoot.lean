module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace P0005

theorem ratio_unique_root_cubic (s : ℝ) (hs : 1 - 2 * s - 3 * s ^ 2 - 2 * s ^ 3 = 0)
    (lo : 0.317182646506 ≤ s) (hi : s ≤ 0.317182646507) :
    let D := (1 - s) ^ 3 * (1 + s)
    let N := 2 * s ^ 2 * (1 - 2 * s - s ^ 2)
    53 * (D / (D + N)) ^ 3 - 95 * (D / (D + N)) ^ 2 + 73 * (D / (D + N)) - 27 = 0 ∧
      ∀ y : ℝ, 53 * y ^ 3 - 95 * y ^ 2 + 73 * y - 27 = 0 → y = D / (D + N) := by
  intro D N
  have hD : 0 < D := mul_pos (pow_pos (by linarith) 3) (by linarith)
  have hN : 0 ≤ N := mul_nonneg (by positivity) (by nlinarith)
  have hDN : D + N ≠ 0 := (by linarith : 0 < D + N).ne'
  have key : (D + N) ^ 3 *
      (53 * (D / (D + N)) ^ 3 - 95 * (D / (D + N)) ^ 2 + 73 * (D / (D + N)) - 27) =
      (-152 * s ^ 9 - 404 * s ^ 8 + 56 * s ^ 7 + 288 * s ^ 6 + 152 * s ^ 5 - 432 * s ^ 4 +
        248 * s ^ 3 - 32 * s ^ 2 - 16 * s + 4) * (1 - 2 * s - 3 * s ^ 2 - 2 * s ^ 3) := by
    field_simp
    simp only [D, N]
    ring
  rw [hs, mul_zero] at key
  have root := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 3 hDN)
  refine ⟨root, fun y hy => ?_⟩
  have hfac : (y - D / (D + N)) * (53 * (y ^ 2 + y * (D / (D + N)) + (D / (D + N)) ^ 2) -
      95 * (y + D / (D + N)) + 73) = 0 := by
    linear_combination hy - root
  have hpos : 0 < 53 * (y ^ 2 + y * (D / (D + N)) + (D / (D + N)) ^ 2) -
      95 * (y + D / (D + N)) + 73 := by
    nlinarith [sq_nonneg (y - D / (D + N)), sq_nonneg (y + D / (D + N) - 190 / 159)]
  linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']

theorem two_thirds_lt_of_cubic (y : ℝ) (hy : 53 * y ^ 3 - 95 * y ^ 2 + 73 * y - 27 = 0) :
    2 / 3 < y := by
  refine lt_of_not_ge fun h => ?_
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (y - 179 / 318))]

end P0005
