module

public import P0026Inverse.Theorems

@[expose] public section

namespace P0026Inverse

open Finset B0056 B0069
open scoped BigOperators ComplexConjugate

noncomputable section

theorem sum_weight_sq (m : ℕ) [NeZero m] :
    ∑ j : ZMod m, (if j = 0 then (2 : ℝ) else 1) ^ 2 = m + 3 := by
  have e : ∀ j : ZMod m, (if j = 0 then (2 : ℝ) else 1) ^ 2 = 1 + if j = 0 then 3 else 0 := by
    intro j
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Fintype.sum_ite_eq',
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one]

theorem cor_cut_sharp (m : ℕ) [NeZero m] (f : ZMod m × ZMod (m + 1) → ℂ)
    (hf : ∀ z, f z = Complex.exp (2 * Real.pi * Complex.I * ((z.1.val * z.2.val : ℕ) : ℂ) / m))
    (u : ZMod m → ℂ) (v : ZMod (m + 1) → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) :
    ‖𝔼 z, f z * u z.1 * v z.2‖ ≤ Real.sqrt ((m : ℝ) + 3) / ((m : ℝ) + 1) := by
  have hf' : f = fun z : ZMod m × ZMod (m + 1) => ZMod.stdAddChar (z.1 * (z.2.val : ZMod m)) := by
    funext z
    rw [hf z, exp_eq_stdAddChar]
  subst hf'
  have h1 : 𝔼 z : ZMod m × ZMod (m + 1),
      ZMod.stdAddChar (z.1 * (z.2.val : ZMod m)) * u z.1 * v z.2 =
        𝔼 b : ZMod (m + 1), v b * 𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m)) := by
    rw [expect_prod_type, Finset.expect_comm]
    refine Finset.expect_congr rfl fun b _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun a _ => ?_
    ring
  have h2 : ‖𝔼 b : ZMod (m + 1), v b * 𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖ ≤
      𝔼 b : ZMod (m + 1), ‖𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖ :=
    (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun b _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hv b))
  have hsum : ∑ b : ZMod (m + 1), ‖𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖ =
      ∑ j : ZMod m, ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ +
        ‖𝔼 a, u a * ZMod.stdAddChar (a * 0)‖ := by
    rw [sum_val_eq_sum_range (m + 1)
        (fun k : ℕ => ‖𝔼 a, u a * ZMod.stdAddChar (a * (k : ZMod m))‖),
      Finset.sum_range_succ, ← sum_val_eq_sum_range m
        (fun k : ℕ => ‖𝔼 a, u a * ZMod.stdAddChar (a * (k : ZMod m))‖)]
    simp only [ZMod.natCast_zmod_val, ZMod.natCast_self]
  have hw : ∑ j : ZMod m, ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ +
        ‖𝔼 a, u a * ZMod.stdAddChar (a * 0)‖ =
      ∑ j : ZMod m, (if j = 0 then (2 : ℝ) else 1) * ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ := by
    have e : ∀ j : ZMod m, (if j = 0 then (2 : ℝ) else 1) *
        ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ = ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ +
          if j = 0 then ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ else 0 := by
      intro j
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  have hg2 : ∑ j : ZMod m, ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖ ^ 2 ≤ 1 := by
    rw [sum_norm_expect_mul_stdAddChar_sq m u]
    exact expect_norm_sq_le_one u hu
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j : ZMod m => if j = 0 then (2 : ℝ) else 1)
    (fun j => ‖𝔼 a, u a * ZMod.stdAddChar (a * j)‖)
  rw [sum_weight_sq m] at hCS
  have hS : ∑ b : ZMod (m + 1), ‖𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖ ≤
      Real.sqrt ((m : ℝ) + 3) := by
    rw [hsum, hw]
    refine Real.le_sqrt_of_sq_le ?_
    calc _ ≤ _ := hCS
      _ ≤ ((m : ℝ) + 3) * 1 := mul_le_mul_of_nonneg_left hg2 (by positivity)
      _ = _ := mul_one _
  rw [h1]
  calc _ ≤ _ := h2
    _ = (∑ b : ZMod (m + 1), ‖𝔼 a, u a * ZMod.stdAddChar (a * (b.val : ZMod m))‖) /
        ((m : ℝ) + 1) := by
      rw [Fintype.expect_eq_sum_div_card, ZMod.card, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := div_le_div_of_nonneg_right hS (by positivity)

theorem cut_sharp_le (m : ℕ) (hm : 0 < m) :
    Real.sqrt ((m : ℝ) + 3) / ((m : ℝ) + 1) ≤ Real.sqrt (2 / ((m : ℝ) + 1)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) hp]
  nlinarith

end

end P0026Inverse
