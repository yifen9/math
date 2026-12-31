module

public import P0064Covering.Theorems

@[expose] public section

noncomputable section

namespace P0064Covering

open B0184 B0185

open Finset Real Filter Topology Classical

@[simps]
def blockEquiv (m k : ℕ) (α : Type) : (Fin m → Fin k → α) ≃ (Fin (m * k) → α) where
  toFun f l := f (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  invFun g i j := g (finProdFinEquiv (i, j))
  left_inv f := by
    funext i j
    simp only [Equiv.symm_apply_apply]
  right_inv g := by
    funext l
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

variable {A B : Type}

theorem power_block (P : Table A B) (k m : ℕ) (z : (Fin (m * k) → A) × (Fin (m * k) → B)) :
    power P (m * k) z =
      power (power P k) m ((blockEquiv m k A).symm z.1, (blockEquiv m k B).symm z.2) := by
  simp only [power, blockEquiv_symm_apply]
  rw [← Fintype.prod_prod_type fun p : Fin m × Fin k =>
    P (z.1 (finProdFinEquiv p), z.2 (finProdFinEquiv p))]
  exact (Fintype.prod_equiv finProdFinEquiv
    (fun p : Fin m × Fin k => P (z.1 (finProdFinEquiv p), z.2 (finProdFinEquiv p)))
    (fun l => P (z.1 l, z.2 l)) fun _ => rfl).symm

theorem T_power_block (P : Table A B) (k m : ℕ) :
    T (power P (m * k)) = T (power (power P k) m) :=
  T_congr (blockEquiv m k A) (blockEquiv m k B) (power_block P k m)

theorem rate_power_block (P : Table A B) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    rate (power P k) m = k * rate P (m * k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [rate, rate, ← T_power_block P k m, Nat.cast_mul, mul_div_assoc', mul_comm (m : ℝ) k,
    mul_div_mul_left _ _ hk']

variable [Fintype A] [Fintype B]

theorem cor_power_Tinf {P : Table A B} (hP : IsLaw P) {k : ℕ} (hk : 0 < k) :
    Tinf (power P k) = k * Tinf P := by
  have h3 : Tendsto (fun m : ℕ => m * k) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hk) tendsto_id
  have h2 : Tendsto (fun m : ℕ => (k : ℝ) * rate P (m * k)) atTop (𝓝 (k * Tinf P)) :=
    ((tendsto_rate hP).comp h3).const_mul _
  have h4 : (fun m : ℕ => (k : ℝ) * rate P (m * k)) = rate (power P k) :=
    funext fun m => (rate_power_block P hk m).symm
  rw [h4] at h2
  exact tendsto_nhds_unique (tendsto_rate (isLaw_power hP k)) h2

theorem cor_power_margin {P : Table A B} (hP : IsLaw P) {k : ℕ} (hk : 0 < k)
    (hlt : M P < E P + T P) :
    M (power P k) < E (power P k) + T (power P k) ∧
      E (power P k) + Tinf (power P k) - M (power P k) = k * (E P + Tinf P - M P) ∧
      IsGreatest {δ : ℝ | 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ r : Extension (power (power P k) n),
        (n : ℝ) * (M (power P k) - E (power P k) + δ) ≤ r.costT}
        (k * (E P + Tinf P - M P)) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨-, -, h3, -⟩ := thm_component_criterion P hP
  have hne : E P + rate P k ≠ M P := fun h => hlt.ne' ((h3 k hk).mp h)
  have hT : (k : ℝ) * rate P k = T (power P k) := by
    rw [rate, mul_div_assoc', mul_div_cancel_left₀ _ hk'.ne']
  have hge : (k : ℝ) * M P - k * E P ≤ T (power P k) := by
    have h := E_add_T_power hP k
    rwa [mul_sub] at h
  have hle : M P ≤ E P + rate P k := by
    by_contra hc
    have h := mul_lt_mul_of_pos_left (not_le.mp hc) hk'
    rw [mul_add, hT] at h
    linarith
  have hstr : (k : ℝ) * M P < k * E P + T (power P k) := by
    have h := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle hne.symm) hk'
    rwa [mul_add, hT] at h
  have hm : E (power P k) + Tinf (power P k) - M (power P k) = k * (E P + Tinf P - M P) := by
    rw [E_power hP, M_power hP, cor_power_Tinf hP hk]
    ring
  have hlt' : M (power P k) < E (power P k) + T (power P k) := by
    rw [E_power hP, M_power hP]
    exact hstr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hg⟩ :=
    thm_component_criterion (power P k) (isLaw_power hP k)
  refine ⟨hlt', hm, ?_⟩
  rw [← hm]
  exact hg hlt'

end P0064Covering
