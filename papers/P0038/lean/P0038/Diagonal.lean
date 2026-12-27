module

public import P0038.Theorems
public import Mathlib.Analysis.SpecialFunctions.Log.Base

public section

namespace P0038

open Finset B0055 B0117 B0055.Statements B0117.Statements

theorem cor_diagonal_rank (k n s : ℕ) (hk : 1 ≤ k)
    (hs : PartitionRankLE (⇑(diagonalForm k n)) s) : n < 2 ^ (k - 1) * (s + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hb := pow_le_bias (diagonalForm (j + 1) n) hs
  rw [sum_signTwo_diagonalForm] at hb
  have hM : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hb' : ((2 ^ j : ℕ) : ℤ) ^ n ≤ 2 ^ s * (((2 ^ j : ℕ) : ℤ) - 1) ^ n := by
    have e3 : (2 : ℤ) ^ (n * (j + 1)) = 2 ^ n * (2 ^ j) ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have e4 : ((2 : ℤ) ^ (j + 1) - 2) ^ n = 2 ^ n * (2 ^ j - 1) ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [e3, e4] at hb
    push_cast
    have h2n : (0 : ℤ) < 2 ^ n := by positivity
    refine le_of_mul_le_mul_left ?_ h2n
    calc (2 : ℤ) ^ n * (2 ^ j) ^ n ≤ 2 ^ s * (2 ^ n * (2 ^ j - 1) ^ n) := hb
      _ = 2 ^ n * (2 ^ s * (2 ^ j - 1) ^ n) := by ring
  have hnat : (2 ^ j) ^ n ≤ 2 ^ s * (2 ^ j - 1) ^ n := by
    have := hb'
    rw [← Nat.cast_one, ← Nat.cast_sub hM] at this
    exact_mod_cast this
  have hlt := lt_of_pow_le_two_pow_mul (2 ^ j) s n hM hnat
  rwa [Nat.add_sub_cancel]

theorem diagonal_rank_log (e n s : ℕ) (he : 2 ≤ e)
    (hs : PartitionRankLE (⇑(diagonalForm e n)) s) :
    (n : ℝ) * (-Real.logb 2 (1 - 2 ^ (1 - (e : ℤ)))) ≤ s := by
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  have hb := pow_le_bias (diagonalForm (j + 1) n) hs
  rw [sum_signTwo_diagonalForm] at hb
  have hbR : (2 : ℝ) ^ (n * (j + 1)) ≤ 2 ^ s * ((2 : ℝ) ^ (j + 1) - 2) ^ n := by
    exact_mod_cast hb
  have hz : (2 : ℝ) ^ (1 - ((j + 1 : ℕ) : ℤ)) * 2 ^ (j + 1) = 2 := by
    rw [← zpow_natCast (2 : ℝ) (j + 1), ← zpow_add₀ two_ne_zero, sub_add_cancel, zpow_one]
  have hq : (2 : ℝ) ^ (j + 1) - 2 = 2 ^ (j + 1) * (1 - 2 ^ (1 - ((j + 1 : ℕ) : ℤ))) := by
    linear_combination hz
  have hpos : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have h4 : (4 : ℝ) ≤ 2 ^ (j + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hqpos : (0 : ℝ) < 1 - 2 ^ (1 - ((j + 1 : ℕ) : ℤ)) := by
    have : (0 : ℝ) < 2 ^ (j + 1) * (1 - 2 ^ (1 - ((j + 1 : ℕ) : ℤ))) := by
      rw [← hq]
      linarith
    exact pos_of_mul_pos_right this hpos.le
  have h1 : (1 : ℝ) ≤ 2 ^ s * (1 - 2 ^ (1 - ((j + 1 : ℕ) : ℤ))) ^ n := by
    rw [hq, mul_pow] at hbR
    have e3 : (2 : ℝ) ^ (n * (j + 1)) = (2 ^ (j + 1)) ^ n := by
      rw [← pow_mul, mul_comm]
    rw [e3] at hbR
    have hP : (0 : ℝ) < (2 ^ (j + 1)) ^ n := by positivity
    refine le_of_mul_le_mul_left ?_ hP
    calc (2 ^ (j + 1) : ℝ) ^ n * 1 = (2 ^ (j + 1)) ^ n := mul_one _
      _ ≤ 2 ^ s * ((2 ^ (j + 1)) ^ n * (1 - 2 ^ (1 - ((j + 1 : ℕ) : ℤ))) ^ n) := hbR
      _ = (2 ^ (j + 1)) ^ n * (2 ^ s * (1 - 2 ^ (1 - ((j + 1 : ℕ) : ℤ))) ^ n) := by ring
  have h2 := Real.logb_nonneg (b := 2) (by norm_num) h1
  rw [Real.logb_mul (by positivity) (pow_pos hqpos n).ne', Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h2
  rw [mul_neg]
  linarith

end P0038
