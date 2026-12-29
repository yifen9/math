module

public import P0031.Theorems
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace P0031

open Finset Filter Asymptotics B0034 B0034.Statements

universe u

theorem eq_zero_of_rank_eq_zero {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : A.rank = 0) : A = 0 := by
  ext i j
  by_contra hij
  have hd : (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa using hij
  have h1 := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at h1
  have h2 := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  omega

theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem cor_monomial_iff {K : Type u} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A.rank = n) : minorCount A = 2 ^ n ↔ IsMonomial A := by
  constructor
  · intro hm
    obtain ⟨P, hP, hr⟩ := (thm_minors K n A).2.1
    rw [hm, hA] at hr
    push_cast at hr
    rw [logb_two_pow] at hr
    simp only [sub_self, mul_zero, add_zero] at hr
    have h0 : (A - P).rank = 0 := by exact_mod_cast le_antisymm hr (Nat.cast_nonneg _)
    rw [← sub_eq_zero.1 (eq_zero_of_rank_eq_zero _ h0)] at hP
    exact hP
  · intro hmon
    have h1 := ((thm_minors K n A).2.2 A 0 hmon (by rw [sub_self, Matrix.rank_zero])).2
    have h2 := (thm_minors K n A).1
    rw [rank_of_isMonomial hmon] at h2
    simp at h1
    exact le_antisymm h1 h2

theorem logb_sum_choose_le (d m : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.logb 2 (∑ j ∈ range (min m d + 1), (d.choose j : ℝ)) ≤
      d * Real.logb 2 (1 + t) - m * Real.logb 2 t := by
  have hS1 : (1 : ℝ) ≤ ∑ j ∈ range (min m d + 1), (d.choose j : ℝ) := by
    have h := single_le_sum (f := fun j => (d.choose j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (mem_range.2 (Nat.succ_pos (min m d)))
    simpa using h
  have hS : (∑ j ∈ range (min m d + 1), (d.choose j : ℝ)) * t ^ m ≤ (1 + t) ^ d := by
    calc (∑ j ∈ range (min m d + 1), (d.choose j : ℝ)) * t ^ m
        ≤ ∑ j ∈ range (min m d + 1), (d.choose j : ℝ) * t ^ j := by
          rw [sum_mul]
          refine sum_le_sum fun j hj => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine pow_le_pow_of_le_one ht0.le ht1 ?_
          have := mem_range.1 hj
          omega
      _ ≤ ∑ j ∈ range (d + 1), (d.choose j : ℝ) * t ^ j := by
          refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) ?_
          intro j _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0.le _)
      _ = (1 + t) ^ d := by
          rw [add_comm 1 t, add_pow]
          refine sum_congr rfl fun j _ => ?_
          rw [one_pow, mul_one, mul_comm]
  have htm : 0 < t ^ m := pow_pos ht0 m
  have hle : ∑ j ∈ range (min m d + 1), (d.choose j : ℝ) ≤ (1 + t) ^ d / t ^ m :=
    (le_div_iff₀ htm).2 hS
  have h1t : (0 : ℝ) < 1 + t := by linarith
  calc Real.logb 2 (∑ j ∈ range (min m d + 1), (d.choose j : ℝ))
      ≤ Real.logb 2 ((1 + t) ^ d / t ^ m) :=
        Real.logb_le_logb_of_le one_lt_two (by linarith) hle
    _ = d * Real.logb 2 (1 + t) - m * Real.logb 2 t := by
        rw [Real.logb_div (pow_pos h1t d).ne' htm.ne', Real.logb_pow, Real.logb_pow]

theorem isLittleO_logb_sum_choose (d m : ℕ → ℕ)
    (hm : (fun i => (m i : ℝ)) =o[atTop] fun i => (d i : ℝ)) :
    (fun i => Real.logb 2 (∑ j ∈ range (min (m i) (d i) + 1), ((d i).choose j : ℝ))) =o[atTop]
      fun i => (d i : ℝ) := by
  refine IsLittleO.of_bound ?_
  intro c hc
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t := min 1 (c * Real.log 2 / 2) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos (mul_pos hc hlog) two_pos)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ c * Real.log 2 / 2 := min_le_right _ _
  have hlt : Real.logb 2 (1 + t) ≤ c / 2 := by
    rw [Real.logb, div_le_iff₀ hlog]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t)
    linarith
  have hL : 0 ≤ -Real.logb 2 t := by
    have := Real.logb_nonpos one_lt_two ht0.le ht1
    linarith
  have hc' : 0 < c / (2 * -Real.logb 2 t + 2) := div_pos hc (by linarith)
  filter_upwards [hm.def hc'] with i hi
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
  have hS1 : (1 : ℝ) ≤ ∑ j ∈ range (min (m i) (d i) + 1), ((d i).choose j : ℝ) := by
    have h := single_le_sum (f := fun j => ((d i).choose j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (mem_range.2 (Nat.succ_pos (min (m i) (d i))))
    simpa using h
  rw [abs_of_nonneg (Real.logb_nonneg one_lt_two hS1)]
  have key := logb_sum_choose_le (d i) (m i) ht0 ht1
  have h1 : (m i : ℝ) * (2 * -Real.logb 2 t + 2) ≤ c * d i := by
    have := mul_le_mul_of_nonneg_right hi (by linarith : (0 : ℝ) ≤ 2 * -Real.logb 2 t + 2)
    rwa [mul_assoc, mul_comm (d i : ℝ), ← mul_assoc,
      div_mul_cancel₀ _ (ne_of_gt (by linarith))] at this
  have h2 : (d i : ℝ) * Real.logb 2 (1 + t) ≤ d i * (c / 2) :=
    mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg _)
  have h3 : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
  linarith

theorem cor_near_monomial_iff (k : ℕ → Type u) [∀ i, Field (k i)] (d : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (k i)) :
    (∃ P : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (k i), (∀ i, IsMonomial (P i)) ∧
        (fun i => ((A i - P i).rank : ℝ)) =o[atTop] fun i => (d i : ℝ)) ↔
      (fun i => (d i : ℝ) - (A i).rank) =o[atTop] (fun i => (d i : ℝ)) ∧
        (fun i => Real.logb 2 (minorCount (A i)) - d i) =o[atTop] fun i => (d i : ℝ) := by
  constructor
  · rintro ⟨P, hP, hr⟩
    have hb : ∀ i, d i ≤ (A i).rank + (A i - P i).rank ∧
        minorCount (A i) ≤ 2 ^ d i *
          ∑ j ∈ range (min (2 * (A i - P i).rank) (d i) + 1), (d i).choose j :=
      fun i => (thm_minors (k i) (d i) (A i)).2.2 (P i) _ (hP i) le_rfl
    have hrd : ∀ i, ((A i).rank : ℝ) ≤ d i := fun i => by
      exact_mod_cast Matrix.rank_le_width (A i)
    have hdr : ∀ i, (d i : ℝ) ≤ (A i).rank + (A i - P i).rank := fun i => by
      exact_mod_cast (hb i).1
    constructor
    · refine (IsBigO.of_bound' (Eventually.of_forall fun i => ?_)).trans_isLittleO hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hrd i]), Nat.abs_cast]
      linarith [hdr i]
    · have hm2 : (fun i => ((2 * (A i - P i).rank : ℕ) : ℝ)) =o[atTop] fun i => (d i : ℝ) := by
        simpa using hr.const_mul_left 2
      have hE := isLittleO_logb_sum_choose d (fun i => 2 * (A i - P i).rank) hm2
      refine (IsBigO.of_bound' (Eventually.of_forall fun i => ?_)).trans_isLittleO (hE.add hr)
      have hS1 : (1 : ℝ) ≤
          ∑ j ∈ range (min (2 * (A i - P i).rank) (d i) + 1), ((d i).choose j : ℝ) := by
        have h := single_le_sum (f := fun j => ((d i).choose j : ℝ)) (fun j _ => Nat.cast_nonneg _)
          (mem_range.2 (Nat.succ_pos (min (2 * (A i - P i).rank) (d i))))
        simpa using h
      have hE0 := Real.logb_nonneg one_lt_two hS1
      have hm0 : (0 : ℝ) < minorCount (A i) := minorCount_pos (A i)
      have hup : Real.logb 2 (minorCount (A i)) ≤ d i + Real.logb 2
          (∑ j ∈ range (min (2 * (A i - P i).rank) (d i) + 1), ((d i).choose j : ℝ)) := by
        have h : (minorCount (A i) : ℝ) ≤ 2 ^ d i *
            ∑ j ∈ range (min (2 * (A i - P i).rank) (d i) + 1), ((d i).choose j : ℝ) := by
          exact_mod_cast (hb i).2
        have h' := Real.logb_le_logb_of_le one_lt_two hm0 h
        rwa [Real.logb_mul (by positivity) (by linarith), logb_two_pow] at h'
      have hlow : ((A i).rank : ℝ) ≤ Real.logb 2 (minorCount (A i)) := by
        have h : ((2 : ℝ) ^ (A i).rank) ≤ minorCount (A i) := by
          exact_mod_cast (thm_minors (k i) (d i) (A i)).1
        have h' := Real.logb_le_logb_of_le one_lt_two (by positivity) h
        rwa [logb_two_pow] at h'
      have hb0 : (0 : ℝ) ≤ (A i - P i).rank := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      constructor <;> (rw [abs_of_nonneg (by linarith)]; linarith [hdr i])
  · rintro ⟨h1, h2⟩
    choose P hP hr using fun i => (thm_minors (k i) (d i) (A i)).2.1
    refine ⟨P, hP, ?_⟩
    have hG := (h2.const_mul_left 1560).add (h1.const_mul_left 1562)
    refine (IsBigO.of_bound' (Eventually.of_forall fun i => ?_)).trans_isLittleO hG
    have h := hr i
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
    refine le_trans ?_ (le_abs_self _)
    linarith

end P0031
