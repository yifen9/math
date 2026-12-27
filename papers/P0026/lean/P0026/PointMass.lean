module

public import P0026.Defs

@[expose] public section

namespace P0026

open Finset B0056
open scoped BigOperators ComplexConjugate

noncomputable section

def pointMass (G : Type*) [AddCommGroup G] [DecidableEq G] : G → ℂ :=
  fun x => if x = 0 then 1 else 0

theorem expect_ite_eq_const {α : Type*} [Fintype α] [DecidableEq α] (a : α) (c : ℂ) :
    𝔼 x : α, (if x = a then c else 0) = c / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact absurd (mem_univ a) h

theorem conjPow_ite_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (x : G) :
    conjPow k (if x = 0 then 1 else 0) = if x = 0 then 1 else 0 := by
  unfold conjPow
  split_ifs
  · exact Function.iterate_fixed (map_one _) k
  · exact Function.iterate_fixed (map_zero _) k

theorem cubeProduct_pointMass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {s : ℕ}
    (x : G) (h : Fin s → G) :
    cubeProduct (fun _ => pointMass G) x h = if x = 0 ∧ h = 0 then 1 else 0 := by
  unfold cubeProduct pointMass
  simp only [conjPow_ite_zero]
  split_ifs with hxh
  · obtain ⟨rfl, rfl⟩ := hxh
    refine Finset.prod_eq_one fun ω _ => ?_
    simp [cubeSum]
  · by_cases hx : x = 0
    · subst hx
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (fun hh => hxh ⟨rfl, hh⟩)
      have hi' : h i ≠ 0 := hi
      refine Finset.prod_eq_zero (mem_univ (fun j => decide (j = i))) ?_
      simp [cubeSum, hi']
    · refine Finset.prod_eq_zero (mem_univ (fun _ => false)) ?_
      simp [cubeSum, hx]

theorem gowersAvg_pointMass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (s : ℕ) :
    gowersAvg s (pointMass G) = ((Fintype.card G : ℂ) ^ (s + 1))⁻¹ := by
  have hprod : ∀ (x : G) (h : Fin s → G), (if x = 0 ∧ h = 0 then (1 : ℂ) else 0) =
      (if x = 0 then 1 else 0) * (if h = 0 then 1 else 0) := by
    intro x h
    split_ifs <;> simp_all
  rw [gowersAvg, gowersInner]
  simp only [cubeProduct_pointMass, hprod]
  rw [← Fintype.expect_mul_expect, expect_ite_eq_const, expect_ite_eq_const, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  ring

theorem norm_gowersAvg_pointMass {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : ℕ) : ‖gowersAvg s (pointMass G)‖ = ((Fintype.card G : ℝ) ^ (s + 1))⁻¹ := by
  rw [gowersAvg_pointMass, norm_inv, norm_pow, Complex.norm_natCast]

theorem gowersNorm_pointMass_pos {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : ℕ) : 0 < gowersNorm s (pointMass G) := by
  rw [gowersNorm_eq, norm_gowersAvg_pointMass]
  have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  positivity

theorem norm_pointMass_le_one {G : Type*} [AddCommGroup G] [DecidableEq G] (x : G) :
    ‖pointMass G x‖ ≤ 1 := by
  unfold pointMass
  split_ifs <;> simp

theorem norm_expect_pointMass_mul_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (w : G → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖𝔼 x, pointMass G x * w x‖ ≤ 1 / Fintype.card G := by
  have h : ∀ x, pointMass G x * w x = if x = 0 then w 0 else 0 := by
    intro x
    unfold pointMass
    split_ifs with hx
    · rw [hx, one_mul]
    · rw [zero_mul]
  simp only [h]
  rw [expect_ite_eq_const, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (hw 0) (Nat.cast_nonneg _)

theorem le_of_pointMass (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] [Nontrivial G]
    (s : ℕ) (C : ℝ) (h : gowersNorm s (pointMass G) ^ C ≤ 1 / Fintype.card G) :
    (2 : ℝ) ^ s / (s + 1) ≤ C := by
  have hN : (1 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  have hN0 : (0 : ℝ) < Fintype.card G := by linarith
  have hδ : gowersNorm s (pointMass G) =
      (((Fintype.card G : ℝ) ^ (s + 1))⁻¹) ^ ((2 : ℝ) ^ s)⁻¹ := by
    rw [gowersNorm_eq, norm_gowersAvg_pointMass]
  have hδpos := gowersNorm_pointMass_pos (G := G) s
  have hlog : Real.log (gowersNorm s (pointMass G) ^ C) =
      -(C * ((s : ℝ) + 1) * Real.log (Fintype.card G)) / (2 : ℝ) ^ s := by
    have hb : (0 : ℝ) < ((Fintype.card G : ℝ) ^ (s + 1))⁻¹ := by positivity
    rw [Real.log_rpow hδpos, hδ, Real.log_rpow hb, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hmain := Real.log_le_log (Real.rpow_pos_of_pos hδpos C) h
  rw [hlog, one_div, Real.log_inv] at hmain
  have hL : 0 < Real.log (Fintype.card G) := Real.log_pos hN
  have hP : (0 : ℝ) < 2 ^ s := by positivity
  have h3 := (div_le_iff₀ hP).1 hmain
  have h4 : (2 : ℝ) ^ s * Real.log (Fintype.card G) ≤
      (C * ((s : ℝ) + 1)) * Real.log (Fintype.card G) := by linarith
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right h4 hL

theorem cor_point_mass_pair (s : ℕ) (A B : Type) [AddCommGroup A] [Fintype A] [AddCommGroup B]
    [Fintype B] [Nontrivial (A × B)] (C : ℝ)
    (hC : ∀ f : A × B → ℂ, (∀ z, ‖f z‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ gowersNorm s f →
      ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
        δ ^ C ≤ ‖𝔼 z : A × B, f z * u z.1 * v z.2‖) :
    (2 : ℝ) ^ s / (s + 1) ≤ C := by
  classical
  obtain ⟨u, v, hu, hv, h⟩ := hC (pointMass (A × B)) norm_pointMass_le_one _
    (gowersNorm_pointMass_pos s) le_rfl
  refine le_of_pointMass (A × B) s C (h.trans ?_)
  simp only [mul_assoc]
  exact norm_expect_pointMass_mul_le _ fun z => norm_mul_le_one (hu _) (hv _)

theorem cor_point_mass_product (s n : ℕ) (A : Fin n → Type) [∀ i, AddCommGroup (A i)]
    [∀ i, Fintype (A i)] [Nontrivial (∀ i, A i)] (C : ℝ)
    (hC : ∀ f : (∀ i, A i) → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ gowersNorm s f →
      ∃ u : ∀ i, A i → ℂ, (∀ i a, ‖u i a‖ ≤ 1) ∧ δ ^ C ≤ ‖𝔼 x, f x * ∏ i, u i (x i)‖) :
    (2 : ℝ) ^ s / (s + 1) ≤ C := by
  classical
  obtain ⟨u, hu, h⟩ := hC (pointMass (∀ i, A i)) norm_pointMass_le_one _
    (gowersNorm_pointMass_pos s) le_rfl
  exact le_of_pointMass (∀ i, A i) s C (h.trans (norm_expect_pointMass_mul_le _ fun x =>
    norm_prod_le_one _ _ fun i _ => hu i _))

end

end P0026
