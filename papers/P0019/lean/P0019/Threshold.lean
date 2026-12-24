module

public import P0019.Cost
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace P0019

theorem log_stirlingSeq_le (n : ℕ) (hn : 0 < n) :
    Real.log (Stirling.stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hstep : ∀ m : ℕ, Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + m)) ≤ 1 / (12 * n) - 1 / (12 * ((n + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := Stirling.log_stirlingSeq_sdiff_le (n + m)
      have ha : ((n + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha1 : ((n + m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have e : (1 : ℝ) / (12 * ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + m : ℕ) : ℝ)) - 1 / (12 * (((n + m : ℕ) : ℝ) + 1)) := by
        rw [div_sub_div _ _ (mul_ne_zero (by norm_num) ha) (mul_ne_zero (by norm_num) ha1),
          div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) ha) ha1)
            (mul_ne_zero (mul_ne_zero (by norm_num) ha) (mul_ne_zero (by norm_num) ha1))]
        ring
      rw [e] at h
      rw [← add_assoc, Nat.cast_succ]
      linarith
  have hlim : Filter.Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (m + n)))
      Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat n)
    exact (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp h1
  have hb : ∀ m : ℕ, Real.log (Stirling.stirlingSeq n) - 1 / (12 * n) ≤
      Real.log (Stirling.stirlingSeq (m + n)) := by
    intro m
    have h := hstep m
    rw [add_comm n m] at h
    have : (0 : ℝ) ≤ 1 / (12 * ((m + n : ℕ) : ℝ)) := by positivity
    linarith
  have := ge_of_tendsto' hlim hb
  linarith

theorem log_factorial_le_stirling (n : ℕ) (hn : 0 < n) :
    Real.log n.factorial ≤ n * Real.log n - n + Real.log n / 2 +
      (Real.log 2 + Real.log Real.pi) / 2 + 1 / (12 * n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := log_stirlingSeq_le n hn
  rw [Stirling.log_stirlingSeq_formula, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul two_ne_zero hn', Real.log_div hn' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

theorem log_factorial_ge_stirling (n : ℕ) (hn : 0 < n) :
    n * Real.log n - n + Real.log n / 2 + (Real.log 2 + Real.log Real.pi) / 2 ≤
      Real.log n.factorial := by
  have h := Stirling.le_log_factorial_stirling hn.ne'
  rw [Real.log_mul two_ne_zero Real.pi_pos.ne'] at h
  exact h

theorem log_one_sub_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) :
    -(∑ i ∈ Finset.range k, x ^ (i + 1) / (i + 1)) - x ^ (k + 1) / (1 - x) ≤
      Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(∑ i ∈ Finset.range k, x ^ (i + 1) / (i + 1)) + x ^ (k + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) k
  rw [abs_of_nonneg h0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem log_two_div_three_bounds :
    -(405465205883 / 1000000000000 : ℝ) ≤ Real.log (2 / 3) ∧
      Real.log (2 / 3) ≤ -(405464996807 / 1000000000000 : ℝ) := by
  have h := log_one_sub_bounds (x := 1 / 3) (by norm_num) (by norm_num) 14
  have h1 : -(405465205883 / 1000000000000 : ℝ) ≤
      -(∑ i ∈ Finset.range 14, (1 / 3 : ℝ) ^ (i + 1) / (i + 1)) -
        (1 / 3 : ℝ) ^ (14 + 1) / (1 - 1 / 3) := by
    norm_num [Finset.sum_range_succ]
  have h2 : -(∑ i ∈ Finset.range 14, (1 / 3 : ℝ) ^ (i + 1) / (i + 1)) +
      (1 / 3 : ℝ) ^ (14 + 1) / (1 - 1 / 3) ≤ -(405464996807 / 1000000000000 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have a := h1.trans h.1
  have b := h.2.trans h2
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at a b
  exact ⟨a, b⟩

theorem log_pi_bounds :
    2 * Real.log 2 - 120782889737 / 500000000000 ≤ Real.log Real.pi ∧
      Real.log Real.pi ≤ 2 * Real.log 2 - 120781501413 / 500000000000 := by
  constructor
  · have hpi : Real.log 3.141592 ≤ Real.log Real.pi :=
      Real.log_le_log (by norm_num) Real.pi_gt_d6.le
    have e : (3.141592 : ℝ) = 2 ^ 2 * (1 - 107301 / 500000) := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hpi
    have h := (log_one_sub_bounds (x := 107301 / 500000) (by norm_num) (by norm_num) 8).1
    have h3 : -(120782889737 / 500000000000 : ℝ) ≤
        -(∑ i ∈ Finset.range 8, (107301 / 500000 : ℝ) ^ (i + 1) / (i + 1)) -
          (107301 / 500000 : ℝ) ^ (8 + 1) / (1 - 107301 / 500000) := by
      norm_num [Finset.sum_range_succ]
    have h4 := h3.trans h
    push_cast at hpi
    linarith
  · have hpi : Real.log Real.pi ≤ Real.log 3.141593 :=
      Real.log_le_log Real.pi_pos Real.pi_lt_d6.le
    have e : (3.141593 : ℝ) = 2 ^ 2 * (1 - 858407 / 4000000) := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hpi
    have h := (log_one_sub_bounds (x := 858407 / 4000000) (by norm_num) (by norm_num) 8).2
    have h3 : -(∑ i ∈ Finset.range 8, (858407 / 4000000 : ℝ) ^ (i + 1) / (i + 1)) +
        (858407 / 4000000 : ℝ) ^ (8 + 1) / (1 - 858407 / 4000000) ≤
          -(120781501413 / 500000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    have h4 := h.trans h3
    push_cast at hpi
    linarith

theorem log_179108_le :
    Real.log 179108 ≤ 17 * Real.log 2 + 312242188729 / 1000000000000 := by
  have h := (log_one_sub_bounds (x := 12009 / 44777) (by norm_num) (by norm_num) 14).1
  have h3 : -(312242188729 / 1000000000000 : ℝ) ≤
      -(∑ i ∈ Finset.range 14, (12009 / 44777 : ℝ) ^ (i + 1) / (i + 1)) -
        (12009 / 44777 : ℝ) ^ (14 + 1) / (1 - 12009 / 44777) := by
    norm_num [Finset.sum_range_succ]
  have h4 := h3.trans h
  rw [show (1 : ℝ) - 12009 / 44777 = 2 ^ 17 / 179108 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h4
  push_cast at h4
  linarith

theorem log_179114_le :
    Real.log 179114 ≤ 17 * Real.log 2 + 156137843757 / 500000000000 := by
  have h := (log_one_sub_bounds (x := 24021 / 89557) (by norm_num) (by norm_num) 14).1
  have h3 : -(156137843757 / 500000000000 : ℝ) ≤
      -(∑ i ∈ Finset.range 14, (24021 / 89557 : ℝ) ^ (i + 1) / (i + 1)) -
        (24021 / 89557 : ℝ) ^ (14 + 1) / (1 - 24021 / 89557) := by
    norm_num [Finset.sum_range_succ]
  have h4 := h3.trans h
  rw [show (1 : ℝ) - 24021 / 89557 = 2 ^ 17 / 179114 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h4
  push_cast at h4
  linarith

theorem log_179109_ge :
    17 * Real.log 2 + 312247764633 / 1000000000000 ≤ Real.log 179109 := by
  have h := (log_one_sub_bounds (x := 48037 / 179109) (by norm_num) (by norm_num) 14).2
  have h3 : -(∑ i ∈ Finset.range 14, (48037 / 179109 : ℝ) ^ (i + 1) / (i + 1)) +
      (48037 / 179109 : ℝ) ^ (14 + 1) / (1 - 48037 / 179109) ≤
        -(312247764633 / 1000000000000 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have h4 := h.trans h3
  rw [show (1 : ℝ) - 48037 / 179109 = 2 ^ 17 / 179109 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h4
  push_cast at h4
  linarith

theorem log_179115_ge :
    17 * Real.log 2 + 312281263221 / 1000000000000 ≤ Real.log 179115 := by
  have h := (log_one_sub_bounds (x := 48043 / 179115) (by norm_num) (by norm_num) 14).2
  have h3 : -(∑ i ∈ Finset.range 14, (48043 / 179115 : ℝ) ^ (i + 1) / (i + 1)) +
      (48043 / 179115 : ℝ) ^ (14 + 1) / (1 - 48043 / 179115) ≤
        -(312281263221 / 1000000000000 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have h4 := h.trans h3
  rw [show (1 : ℝ) - 48043 / 179115 = 2 ^ 17 / 179115 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h4
  push_cast at h4
  linarith

noncomputable def costExponent (r : ℕ) : ℝ :=
  Real.log r.factorial - 16 * ((r + 1) * Real.log 2 + 5 * Real.log r)

theorem cost_lt_iff {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) < c ↔
      costExponent r < 16 * Real.log c := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hd : (0 : ℝ) < 2 ^ (r + 1) * (r : ℝ) ^ 5 := mul_pos (by positivity) (pow_pos hr0 5)
  have hpos : 0 < (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) :=
    div_pos (Real.rpow_pos_of_pos hf _) hd
  have e : Real.log ((r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5)) =
      costExponent r / 16 := by
    rw [Real.log_div (Real.rpow_pos_of_pos hf _).ne' hd.ne', Real.log_rpow hf,
      Real.log_mul (by positivity) (pow_pos hr0 5).ne', Real.log_pow, Real.log_pow, costExponent]
    push_cast
    ring
  rw [← Real.log_lt_log_iff hpos hc, e]
  constructor <;> intro h <;> linarith

theorem costExponent_succ (k : ℕ) :
    costExponent (k + 1) =
      costExponent k + 80 * Real.log k - 79 * Real.log ((k : ℝ) + 1) - 16 * Real.log 2 := by
  simp only [costExponent]
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

theorem costExponent_le_succ {k : ℕ} (hk : 65615 ≤ k) : costExponent k ≤ costExponent (k + 1) := by
  rw [costExponent_succ]
  have hk' : (65615 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  set t := 1 / ((k : ℝ) + 1) with htdef
  have ht1 : t * ((k : ℝ) + 1) = 1 := by rw [htdef]; exact div_mul_cancel₀ 1 hk1
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have ht2 : t ≤ 1 := by nlinarith
  have hb : 1 + (79 : ℝ) * -t ≤ (1 + -t) ^ 79 := by
    exact_mod_cast one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) 79
  have e : (1 + -t) * ((k : ℝ) + 1) = k := by linear_combination (-1 : ℝ) * ht1
  have hc : (2 : ℝ) ^ 16 ≤ k * (1 + 79 * -t) := by nlinarith
  have key : (2 : ℝ) ^ 16 * ((k : ℝ) + 1) ^ 79 ≤ (k : ℝ) ^ 80 := by
    calc (2 : ℝ) ^ 16 * ((k : ℝ) + 1) ^ 79 ≤ k * (1 + 79 * -t) * ((k : ℝ) + 1) ^ 79 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ k * (1 + -t) ^ 79 * ((k : ℝ) + 1) ^ 79 := by gcongr
      _ = k * ((1 + -t) * ((k : ℝ) + 1)) ^ 79 := by rw [mul_pow, mul_assoc]
      _ = (k : ℝ) ^ 80 := by rw [e, ← pow_succ']
  have hlog := Real.log_le_log (by positivity) key
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem costExponent_mono {a b : ℕ} (ha : 65615 ≤ a) (hab : a ≤ b) :
    costExponent a ≤ costExponent b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (costExponent_le_succ (by omega))

theorem costExponent_lt_small {r : ℕ} (h1 : 65536 ≤ r) (h2 : r ≤ 65664) :
    costExponent r < 16 * Real.log (2 / 3) := by
  have hr : (65536 : ℝ) ≤ r := by exact_mod_cast h1
  have hr2 : (r : ℝ) ≤ 65664 := by exact_mod_cast h2
  have hr0 : (0 : ℝ) < r := by linarith
  have hfac : Real.log r.factorial ≤ r * Real.log r := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_le_pow r)
  have e : Real.log 65536 = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]
    norm_num
  have hlog : Real.log r ≤ 16 * Real.log 2 + 1 / 512 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr0 (by norm_num : (0 : ℝ) < 65536))
    rw [Real.log_div hr0.ne' (by norm_num), e] at h
    linarith
  have hm := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ r - 80 by linarith)
  have h23 := log_two_div_three_bounds.1
  have hl2 := Real.log_two_gt_d9
  simp only [costExponent]
  linarith

theorem costExponent_le_of {N : ℕ} (hN : 80 ≤ N) {a p : ℝ}
    (hl : Real.log N ≤ 17 * Real.log 2 + a) (hπ : Real.log Real.pi ≤ 2 * Real.log 2 + p) :
    costExponent N ≤ (N - 159 / 2) * (17 * Real.log 2 + a) - N + (3 * Real.log 2 + p) / 2 +
      1 / (12 * N) - 16 * (N + 1) * Real.log 2 := by
  have hs := log_factorial_le_stirling N (by omega)
  have hN' : (80 : ℝ) ≤ N := by exact_mod_cast hN
  have hm := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ N - 159 / 2 by linarith)
  simp only [costExponent]
  linarith

theorem le_costExponent_of {N : ℕ} (hN : 80 ≤ N) {b p : ℝ}
    (hl : 17 * Real.log 2 + b ≤ Real.log N) (hπ : 2 * Real.log 2 + p ≤ Real.log Real.pi) :
    (N - 159 / 2) * (17 * Real.log 2 + b) - N + (3 * Real.log 2 + p) / 2 -
      16 * (N + 1) * Real.log 2 ≤ costExponent N := by
  have hs := log_factorial_ge_stirling N (by omega)
  have hN' : (80 : ℝ) ≤ N := by exact_mod_cast hN
  have hm := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ N - 159 / 2 by linarith)
  simp only [costExponent]
  linarith

theorem costExponent_179108 : costExponent 179108 < 16 * Real.log (2 / 3) := by
  have h := costExponent_le_of (N := 179108) (a := 312242188729 / 1000000000000)
    (by norm_num) (by exact_mod_cast log_179108_le)
    (p := -(120781501413 / 500000000000)) (by linarith [log_pi_bounds.2])
  have h23 := log_two_div_three_bounds.1
  have hl2 := Real.log_two_lt_d9
  push_cast at h
  linarith

theorem costExponent_179109 : 16 * Real.log (2 / 3) ≤ costExponent 179109 := by
  have h := le_costExponent_of (N := 179109) (b := 312247764633 / 1000000000000)
    (by norm_num) (by exact_mod_cast log_179109_ge)
    (p := -(120782889737 / 500000000000)) (by linarith [log_pi_bounds.1])
  have h23 := log_two_div_three_bounds.2
  have hl1 := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem costExponent_179114 : costExponent 179114 < 0 := by
  have h := costExponent_le_of (N := 179114) (a := 156137843757 / 500000000000)
    (by norm_num) (by exact_mod_cast log_179114_le)
    (p := -(120781501413 / 500000000000)) (by linarith [log_pi_bounds.2])
  have hl2 := Real.log_two_lt_d9
  push_cast at h
  linarith

theorem costExponent_179115 : 0 ≤ costExponent 179115 := by
  have h := le_costExponent_of (N := 179115) (b := 312281263221 / 1000000000000)
    (by norm_num) (by exact_mod_cast log_179115_ge)
    (p := -(120782889737 / 500000000000)) (by linarith [log_pi_bounds.1])
  have hl1 := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem cor_cost_threshold {r : ℕ} (hr : 2 ≤ r) :
    ((r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) < 2 / 3 ↔ r ≤ 179108) ∧
    ((r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) < 1 ↔ r ≤ 179114) := by
  have h23 : 16 * Real.log (2 / 3) < 0 := by
    have := Real.log_neg (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
    linarith
  rw [cost_lt_iff (r := r) (c := 2 / 3) (by omega) (by norm_num),
    cost_lt_iff (r := r) (c := 1) (by omega) one_pos, Real.log_one, mul_zero]
  rcases le_or_gt r 65536 with h1 | h1
  · have hL := cor_cost_lt hr (le_trans h1 (by norm_num))
    rw [cost_lt_iff (r := r) (c := 2 / 3) (by omega) (by norm_num)] at hL
    exact ⟨⟨fun _ => by omega, fun _ => hL⟩, ⟨fun _ => by omega, fun _ => by linarith⟩⟩
  rcases le_or_gt r 65664 with h2 | h2
  · have hL := costExponent_lt_small h1.le h2
    exact ⟨⟨fun _ => by omega, fun _ => hL⟩, ⟨fun _ => by omega, fun _ => by linarith⟩⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    have := costExponent_mono (a := 179109) (b := r) (by norm_num) (by omega)
    linarith [costExponent_179109]
  · exact lt_of_le_of_lt (costExponent_mono (by omega) h) costExponent_179108
  · by_contra hc
    have := costExponent_mono (a := 179115) (b := r) (by norm_num) (by omega)
    linarith [costExponent_179115]
  · exact lt_of_le_of_lt (costExponent_mono (by omega) h) costExponent_179114

end P0019
