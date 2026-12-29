module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements B0031.Statements

theorem sum_fin_one_fin_two (f : (Fin 1 → Fin 2) → ℂ) :
    ∑ d, f d = f (fun _ => 0) + f (fun _ => 1) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) f (fun b => f fun _ => b)
    fun d => congrArg f (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)]
  exact Fin.sum_univ_two _

theorem cubeRoot_ne_zero : cubeRoot ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp [cubeRoot] at h1

theorem traceD_rhoPow_one_ne_vecMulVec (v w : (Fin 1 → Config3) → ℂ) :
    traceD (rhoPow 1) ≠ vecMulVec v w := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : Fin 1 → Config3, x = fun _ => (0, 1, 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 1 → Config3, y = fun _ => (0, 0, 1) := ⟨_, rfl⟩
  have h6 : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have ha : cubeRoot ^ 2 / ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 cubeRoot_ne_zero) h6
  have hb : (1 : ℂ) / ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := div_ne_zero one_ne_zero h6
  have hxy : traceD (rhoPow 1) x y = 0 := by
    unfold traceD
    rw [sum_fin_one_fin_two]
    simp [hx, hy, rhoPow, statePow, vecMulVec_apply, state]
  have hxx : traceD (rhoPow 1) x x =
      cubeRoot ^ 2 / ((Real.sqrt 6 : ℝ) : ℂ) * star (cubeRoot ^ 2 / ((Real.sqrt 6 : ℝ) : ℂ)) := by
    unfold traceD
    rw [sum_fin_one_fin_two]
    simp [hx, rhoPow, statePow, vecMulVec_apply, state]
  have hyy : traceD (rhoPow 1) y y =
      (1 : ℂ) / ((Real.sqrt 6 : ℝ) : ℂ) * star ((1 : ℂ) / ((Real.sqrt 6 : ℝ) : ℂ)) := by
    unfold traceD
    rw [sum_fin_one_fin_two]
    simp [hy, rhoPow, statePow, vecMulVec_apply, state]
  simp only [h, vecMulVec_apply] at hxy hxx hyy
  rcases mul_eq_zero.mp hxy with h0 | h0
  · rw [h0, zero_mul] at hxx
    exact mul_ne_zero ha (star_ne_zero.mpr ha) hxx.symm
  · rw [h0, mul_zero] at hyy
    exact mul_ne_zero hb (star_ne_zero.mpr hb) hyy.symm

end P0009Marginal
