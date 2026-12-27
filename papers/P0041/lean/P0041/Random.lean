module

public import P0041.Uniform
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi

public section

namespace P0041

open MeasureTheory B0120

theorem sum_sign_mul_star_eq_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∑ ω : Fin m → Bool, (if ω i then (1 : ℂ) else -1) * star (if ω j then (1 : ℂ) else -1) =
      0 := by
  let τ : (Fin m → Bool) → (Fin m → Bool) := fun ω => Function.update ω i (!ω i)
  have hτ : Function.Involutive τ := fun ω => by simp [τ]
  have hf : ∀ ω, (if τ ω i then (1 : ℂ) else -1) * star (if τ ω j then (1 : ℂ) else -1) =
      -((if ω i then (1 : ℂ) else -1) * star (if ω j then (1 : ℂ) else -1)) := fun ω => by
    have h1 : τ ω i = !ω i := Function.update_self _ _ _
    have h2 : τ ω j = ω j := Function.update_of_ne hij.symm _ _
    rw [h1, h2]
    rcases Bool.eq_false_or_eq_true (ω i) with h | h <;> simp [h]
  have hS : ∑ ω : Fin m → Bool, (if ω i then (1 : ℂ) else -1) * star (if ω j then (1 : ℂ) else -1) =
      -∑ ω : Fin m → Bool,
        (if ω i then (1 : ℂ) else -1) * star (if ω j then (1 : ℂ) else -1) := by
    calc _ = ∑ ω : Fin m → Bool,
          (if τ ω i then (1 : ℂ) else -1) * star (if τ ω j then (1 : ℂ) else -1) :=
          (Equiv.sum_comp (Function.Involutive.toPerm τ hτ) (fun ω : Fin m → Bool =>
            (if ω i then (1 : ℂ) else -1) * star (if ω j then (1 : ℂ) else -1))).symm
      _ = ∑ ω : Fin m → Bool,
          -((if ω i then (1 : ℂ) else -1) * star (if ω j then (1 : ℂ) else -1)) :=
          Finset.sum_congr rfl fun ω _ => hf ω
      _ = _ := Finset.sum_neg_distrib _
  have h2 : (2 : ℂ) * ∑ ω : Fin m → Bool,
      (if ω i then (1 : ℂ) else -1) * star (if ω j then (1 : ℂ) else -1) = 0 := by
    linear_combination hS
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem cor_signs (k l m : ℕ) (M : Fin m → Matrix (Fin l) (Fin k) ℂ) :
    ∃ ε : Fin m → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 / (∑ i, ((M i).rank : ℝ)) ≤
        ((∑ i, ε i • M i).rank : ℝ) := by
  have := isProbabilityMeasure_uniform (Fin m → Bool)
  have hd1 : ∀ i (ω : Fin m → Bool), ‖(if ω i then (1 : ℂ) else -1)‖ = 1 := fun i ω => by
    split_ifs <;> simp
  have hη : ∀ i, 1 - 0 ≤ ∫ ω, ‖(if ω i then (1 : ℂ) else -1)‖ ^ 2 ∂
      ((Fintype.card (Fin m → Bool) : ENNReal)⁻¹ • Measure.count : Measure (Fin m → Bool)) :=
    fun i => by
    rw [integral_uniform]
    simp only [hd1, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
    norm_num
  have h := R0286 k l m M (Fin m → Bool)
    ((Fintype.card (Fin m → Bool) : ENNReal)⁻¹ • Measure.count)
    (fun i ω => if ω i then (1 : ℂ) else -1) 0 0 le_rfl (fun _ => measurable_of_finite _)
    (fun i ω => (hd1 i ω).le) hη (fun i j hij => by
      rw [integral_uniform, sum_sign_mul_star_eq_zero hij, smul_zero, norm_zero])
  simp only [sub_zero, one_mul, zero_mul] at h
  obtain ⟨ω, hω⟩ := exists_le_of_le_integral _ _ _ h
  refine ⟨fun i => if ω i then 1 else -1, fun i => ?_, hω⟩
  show (if ω i then (1 : ℂ) else -1) = 1 ∨ (if ω i then (1 : ℂ) else -1) = -1
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem integral_fourier_one (T : ℝ) [Fact (0 < T)] :
    ∫ x, fourier 1 x ∂(AddCircle.haarAddCircle : Measure (AddCircle T)) = 0 := by
  have h := congrFun (fourierCoeff_const (T := T) (1 : ℂ)) (-1)
  simpa [fourierCoeff] using h

theorem cor_phases (T : ℝ) [Fact (0 < T)] (k l m : ℕ) (M : Fin m → Matrix (Fin l) (Fin k) ℂ) :
    (ncRank (fun i => (M i).mulVecLin) : ℝ) ^ 2 / (∑ i, ((M i).rank : ℝ)) ≤
      ∫ θ, ((∑ i, fourier 1 (θ i) • M i).rank : ℝ) ∂(Measure.pi fun _ : Fin m =>
        (AddCircle.haarAddCircle : Measure (AddCircle T))) := by
  have hd1 : ∀ x : AddCircle T, ‖fourier 1 x‖ = 1 := fun x => by
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hoff : ∀ i j : Fin m, i ≠ j → ∫ θ, fourier 1 (θ i) * star (fourier 1 (θ j)) ∂(Measure.pi
      fun _ : Fin m => (AddCircle.haarAddCircle : Measure (AddCircle T))) = 0 := by
    intro i j hij
    let g : Fin m → AddCircle T → ℂ := fun n x =>
      (if n = i then fourier 1 x else 1) * (if n = j then star (fourier 1 x) else 1)
    have hprod : ∀ θ : Fin m → AddCircle T,
        fourier 1 (θ i) * star (fourier 1 (θ j)) = ∏ n, g n (θ n) := fun θ => by
      simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    simp only [hprod]
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hg : ∀ x, g i x = fourier 1 x := fun x => by simp [g, hij]
    exact (congrArg (fun f : AddCircle T → ℂ => ∫ x, f x ∂AddCircle.haarAddCircle)
      (funext hg)).trans (integral_fourier_one T)
  have h := R0286 k l m M (Fin m → AddCircle T)
    (Measure.pi fun _ : Fin m => (AddCircle.haarAddCircle : Measure (AddCircle T)))
    (fun i θ => fourier 1 (θ i)) 0 0 le_rfl
    (fun i => (fourier 1).continuous.measurable.comp (measurable_pi_apply i))
    (fun i θ => (hd1 (θ i)).le) (fun i => by simp)
    (fun i j hij => by rw [hoff i j hij, norm_zero])
  simpa only [sub_zero, one_mul, zero_mul] using h

end P0041
