module

public import P0064.Theorems

@[expose] public section

noncomputable section

namespace P0064

open B0184 Finset Real Filter Topology

def wordEquiv (m k : ℕ) (A : Type) : (Fin (m * k) → A) ≃ (Fin m → Fin k → A) where
  toFun x i l := x (finProdFinEquiv (i, l))
  invFun w n := w (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
  left_inv x := by
    funext n
    show x (finProdFinEquiv ((finProdFinEquiv.symm n).1, (finProdFinEquiv.symm n).2)) = x n
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv w := by
    funext i l
    show w (finProdFinEquiv.symm (finProdFinEquiv (i, l))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, l))).2 = w i l
    rw [Equiv.symm_apply_apply]

variable {A B : Type}

theorem power_power (P : Table A B) (m k : ℕ)
    (z : (Fin m → Fin k → A) × (Fin m → Fin k → B)) :
    power (power P k) m z =
      power P (m * k) ((wordEquiv m k A).symm z.1, (wordEquiv m k B).symm z.2) := by
  simp only [power]
  rw [← Fintype.prod_prod_type']
  refine Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_
  show P (z.1 p.1 p.2, z.2 p.1 p.2) = P (z.1 (finProdFinEquiv.symm (finProdFinEquiv p)).1
    (finProdFinEquiv.symm (finProdFinEquiv p)).2, z.2 (finProdFinEquiv.symm (finProdFinEquiv p)).1
    (finProdFinEquiv.symm (finProdFinEquiv p)).2)
  rw [Equiv.symm_apply_apply]

theorem T_power_power (P : Table A B) (m k : ℕ) :
    T (power (power P k) m) = T (power P (m * k)) :=
  T_congr (wordEquiv m k A) (wordEquiv m k B) (power_power P m k)

theorem rate_power (P : Table A B) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    rate (power P k) m = k * rate P (m * k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold rate
  rw [T_power_power, Nat.cast_mul, ← mul_div_mul_right (T (power P (m * k))) (m : ℝ) hk',
    mul_div_assoc', mul_comm (k : ℝ)]

theorem cor_power_rate [Fintype A] [Fintype B] (P : Table A B) (hP : IsLaw P) {k : ℕ}
    (hk : 0 < k) : Tinf (power P k) = k * Tinf P := by
  have h1 := tendsto_rate (isLaw_power hP k)
  have hs : Tendsto (fun m : ℕ => m * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => by nlinarith⟩
  have h2 : Tendsto (fun m : ℕ => (k : ℝ) * rate P (m * k)) atTop (𝓝 ((k : ℝ) * Tinf P)) :=
    ((tendsto_rate hP).comp hs).const_mul (k : ℝ)
  have e : rate (power P k) = fun m => (k : ℝ) * rate P (m * k) := funext (rate_power P hk)
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

theorem cor_doubling (P : Table A B) (k : ℕ) (h : T (power P (2 ^ k)) < 2 ^ k * T P) :
    ∃ j : ℕ, j < k ∧ T (power (power P (2 ^ j)) 2) < 2 * T (power P (2 ^ j)) := by
  by_contra hc
  simp only [not_exists, not_and, not_lt] at hc
  have key : ∀ j, j ≤ k → (2 : ℝ) ^ j * T P ≤ T (power P (2 ^ j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, pow_zero, one_mul, T_power_one]
    | succ j ih =>
      intro hj
      have h1 := hc j (by omega)
      rw [T_power_double, ← pow_succ'] at h1
      calc (2 : ℝ) ^ (j + 1) * T P = 2 * (2 ^ j * T P) := by ring
        _ ≤ 2 * T (power P (2 ^ j)) := by linarith [ih (by omega)]
        _ ≤ T (power P (2 ^ (j + 1))) := h1
  linarith [key k le_rfl]

theorem cor_dyadic :
    ∃ j : ℕ, j < 400 ∧
      T (power (power (erasure (1 / (400 * ((2 ^ 400 : ℕ) : ℝ)))) (2 ^ j)) 2) <
        2 * T (power (erasure (1 / (400 * ((2 ^ 400 : ℕ) : ℝ)))) (2 ^ j)) :=
  thm_strict_subadditivity.1.2.2.2

end P0064
