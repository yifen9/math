module

public import P0040.Theorems

@[expose] public section

namespace P0040

open B0122

theorem exp_two_pi_div_three :
    Complex.exp (2 * Real.pi * Complex.I / 3) = primitiveCubeRoot := by
  have e : 2 * (Real.pi : ℂ) * Complex.I / 3 =
      ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> norm_num [primitiveCubeRoot]

theorem exp_four_pi_div_three :
    Complex.exp (4 * Real.pi * Complex.I / 3) = primitiveCubeRoot ^ 2 := by
  have e : 4 * (Real.pi : ℂ) * Complex.I / 3 = ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) := by
    push_cast
    ring
  rw [e, Complex.exp_nat_mul, exp_two_pi_div_three]

theorem cubeRootVector_apply_of_root {ω s : ℂ} (hω : ω ^ 2 + ω + 1 = 0)
    (c : Fin 4 → Fin 2) :
    cubeRootVector ω s c = s * (![![![![0, 0], ![0, 1]], ![![0, ω], ![ω ^ 2, 0]]],
      ![![![0, ω ^ 2], ![ω, 0]], ![![1, 0], ![0, 0]]]] : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
        (c 0) (c 1) (c 2) (c 3) := by
  simp only [cubeRootVector, Finset.sum_apply, schmidtTermZeroOne_apply, Fin.sum_univ_four]
  generalize c 0 = y₀
  generalize c 1 = y₁
  generalize c 2 = y₂
  generalize c 3 = y₃
  fin_cases y₀ <;> fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y₃ <;>
    simp [schmidtLeftZeroOne, schmidtRightZeroOne, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  all_goals linear_combination (-s / 2) * hω

theorem cor_cubeRoot_closed_form (c : Fin 4 → Fin 2) :
    cubeRootVector primitiveCubeRoot cubeRootNormalization c = cubeRootNormalization *
      (![![![![0, 0], ![0, 1]],
          ![![0, Complex.exp (2 * Real.pi * Complex.I / 3)],
            ![Complex.exp (4 * Real.pi * Complex.I / 3), 0]]],
        ![![![0, Complex.exp (4 * Real.pi * Complex.I / 3)],
            ![Complex.exp (2 * Real.pi * Complex.I / 3), 0]],
          ![![1, 0], ![0, 0]]]] : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
        (c 0) (c 1) (c 2) (c 3) := by
  rw [exp_two_pi_div_three, exp_four_pi_div_three]
  exact cubeRootVector_apply_of_root primitiveCubeRoot_sq_add_add_one c

end P0040
