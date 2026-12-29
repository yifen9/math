module

public import P0017Scalar.Simultaneous
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

universe u

namespace P0017Scalar

open B0073 Filter Topology

theorem log_le_pow_two_mul {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.log x ≤ j * Real.log 2 + x / 2 ^ j - 1 := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx h2)
  rw [Real.log_div hx.ne' h2.ne', Real.log_pow] at h
  linarith

theorem eight_small {κ l c0 s a m : ℝ} (hc0 : 0 < c0) (hl0 : 0 ≤ l)
    (hmq : m + 2 * a = s * s) (hm0 : 0 ≤ m) (hmU : m ≤ 2 * ((κ - 1) * (s - 1)) + 1)
    (hφ : 0 ≤ c0 * (s * s / 2 - ((κ - 1) * (s - 1) + 1 / 2)) ^ 2 -
      (c0 + 8 * ((κ - 1) * (s - 1) + 1 / 2) * (1 + l) + 4) *
        (s * s / 2 - ((κ - 1) * (s - 1) + 1 / 2)) - 4 * ((κ - 1) * (s - 1) + 1 / 2) ^ 2)
    (hd : 0 ≤ 2 * c0 * (s * s / 2 - ((κ - 1) * (s - 1) + 1 / 2)) -
      (c0 + 8 * ((κ - 1) * (s - 1) + 1 / 2) * (1 + l) + 4)) :
    4 * a * m * (1 + l) + m ^ 2 + 4 * a ≤ c0 * (a * (a - 1)) := by
  set U := (κ - 1) * (s - 1) + 1 / 2 with hU
  set A0 := s * s / 2 - U with hA0
  have hU0 : 0 ≤ U := by linarith
  have hUl : 0 ≤ 8 * U * (1 + l) := mul_nonneg (by linarith) (by linarith)
  have hcA : 0 < c0 * A0 := by linarith
  have hA0pos : 0 < A0 := pos_of_mul_pos_right hcA hc0.le
  have haA : A0 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have h1 : 4 * a * m * (1 + l) + m ^ 2 + 4 * a ≤ 8 * a * U * (1 + l) + 4 * U ^ 2 + 4 * a := by
    have e1 : 0 ≤ 4 * a * (1 + l) * (2 * U - m) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have e2 : 0 ≤ (2 * U - m) * (2 * U + m) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h3 : 0 ≤ c0 * (a - A0) := mul_nonneg hc0.le (by linarith)
  have h2 : 0 ≤ (a - A0) * (c0 * (a + A0) - (c0 + 8 * U * (1 + l) + 4)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem eight_of_small {κ l c0 s a m : ℝ} (hκ : 1 < κ) (hc0 : 0 < c0)
    (hlog : c0 * Real.log κ ≤ 8) (hl0 : 0 ≤ l) (ha1 : 1 ≤ a)
    (hmq : m + 2 * a = s * s) (hm0 : 0 ≤ m) (hmU : m ≤ 2 * ((κ - 1) * (s - 1)) + 1)
    (hφ : 0 ≤ c0 * (s * s / 2 - ((κ - 1) * (s - 1) + 1 / 2)) ^ 2 -
      (c0 + 8 * ((κ - 1) * (s - 1) + 1 / 2) * (1 + l) + 4) *
        (s * s / 2 - ((κ - 1) * (s - 1) + 1 / 2)) - 4 * ((κ - 1) * (s - 1) + 1 / 2) ^ 2)
    (hd : 0 ≤ 2 * c0 * (s * s / 2 - ((κ - 1) * (s - 1) + 1 / 2)) -
      (c0 + 8 * ((κ - 1) * (s - 1) + 1 / 2) * (1 + l) + 4)) :
    4 * a * m * (1 + l) + m ^ 2 + 4 * a ≤ 8 / Real.log κ * (a * (a - 1)) := by
  have hpos : 0 < Real.log κ := Real.log_pos hκ
  have hc : c0 ≤ 8 / Real.log κ := by
    rw [le_div_iff₀ hpos]
    exact hlog
  exact (eight_small hc0 hl0 hmq hm0 hmU hφ hd).trans
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (by linarith) (by linarith)))

theorem eight_reduce {κ s a m l c : ℝ} (hκ : 2 ≤ κ) (hs4 : 4 * κ ≤ s) (hc : 0 ≤ c)
    (hmq : m + 2 * a = s * s) (hm0 : 0 ≤ m) (hmU : m ≤ 2 * ((κ - 1) * (s - 1)) + 1)
    (hl : 2 * l ≤ κ + 5) (hl0 : 0 ≤ l)
    (hW : 4 * ((κ - 1) * (κ + 7) * s) + 16 * κ ^ 2 + 4 ≤ c * (s * s / 2 - κ * s - 1)) :
    4 * a * m * (1 + l) + m ^ 2 + 4 * a ≤ c * (a * (a - 1)) := by
  have hs0 : 0 ≤ s := by linarith
  have hm' : m ≤ 2 * (κ - 1) * s := by nlinarith
  have hsa : s * s ≤ 4 * a := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs4)]
  have ha0 : 0 ≤ a := by nlinarith [mul_self_nonneg s]
  have ha1 : s * s / 2 - κ * s - 1 ≤ a - 1 := by nlinarith
  have hb0 : 0 ≤ 2 * (κ - 1) * s := mul_nonneg (by linarith) hs0
  have e1 : m * (1 + l) ≤ (2 * (κ - 1) * s) * ((κ + 7) / 2) :=
    mul_le_mul hm' (by linarith) (by linarith) hb0
  have e2 : m * m ≤ (2 * (κ - 1) * s) * (2 * (κ - 1) * s) := mul_self_le_mul_self hm0 hm'
  have e3 : (2 * (κ - 1) * s) * (2 * (κ - 1) * s) ≤ 4 * κ ^ 2 * (s * s) := by
    have : 0 ≤ (s * s) * (2 * κ - 1) := mul_nonneg (mul_self_nonneg s) (by linarith)
    nlinarith
  have e4 : 4 * a * (m * (1 + l)) ≤ 4 * a * ((2 * (κ - 1) * s) * ((κ + 7) / 2)) :=
    mul_le_mul_of_nonneg_left e1 (by linarith)
  have e5 : 4 * κ ^ 2 * (s * s) ≤ 4 * κ ^ 2 * (4 * a) :=
    mul_le_mul_of_nonneg_left hsa (by positivity)
  have e6 : a * (4 * ((κ - 1) * (κ + 7) * s) + 16 * κ ^ 2 + 4) ≤
      a * (c * (s * s / 2 - κ * s - 1)) := mul_le_mul_of_nonneg_left hW ha0
  have e7 : 0 ≤ c * a * ((a - 1) - (s * s / 2 - κ * s - 1)) :=
    mul_nonneg (mul_nonneg hc ha0) (by linarith)
  nlinarith

theorem eight_large {κ s J : ℝ} (hκ : 16 ≤ κ) (hJ : 0 ≤ J)
    (hlog : Real.log κ ≤ (J + 1) * Real.log 2) (hs : κ ^ 2 * (J + 2) ≤ s) :
    4 * ((κ - 1) * (κ + 7) * s) + 16 * κ ^ 2 + 4 ≤ 8 / Real.log κ * (s * s / 2 - κ * s - 1) := by
  have hpos : 0 < Real.log κ := Real.log_pos (by linarith)
  have hL2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hκ0 : 0 ≤ κ := by linarith
  have hk2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have hs2 : 2 * κ ^ 2 ≤ s := by nlinarith [mul_nonneg hk2 hJ]
  have hs0 : 0 ≤ s := by linarith
  have hs512 : 512 ≤ s := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  have hW0 : 0 ≤ 4 * ((κ - 1) * (κ + 7) * s) + 16 * κ ^ 2 + 4 := by
    have : 0 ≤ (κ - 1) * (κ + 7) * s := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs0
    linarith
  have hJL : (J + 1) * Real.log 2 ≤ (J + 1) * (7 / 10) :=
    mul_le_mul_of_nonneg_left hL2.le (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (hlog.trans hJL) hW0
  have hW' : 4 * ((κ - 1) * (κ + 7) * s) + 16 * κ ^ 2 + 4 ≤
      11 / 2 * (κ ^ 2 * s) + 16 * κ ^ 2 + 4 := by
    nlinarith [mul_nonneg (mul_nonneg hκ0 hs0) (sub_nonneg.mpr hκ)]
  have h2 := mul_le_mul_of_nonneg_right hW'
    (show (0 : ℝ) ≤ (J + 1) * (7 / 10) by positivity)
  have hC : s * (κ ^ 2 * (J + 2)) ≤ s * s := mul_le_mul_of_nonneg_left hs hs0
  have hA : 0 ≤ 3 / 20 * (κ ^ 2 * s) - 56 / 5 * κ ^ 2 - 14 / 5 := by
    nlinarith [mul_le_mul_of_nonneg_left hs512 hk2]
  have hD := mul_nonneg (show (0 : ℝ) ≤ J + 1 by linarith) hA
  have hks : 8192 ≤ κ * s := by nlinarith
  have hB : 0 ≤ 4 * (κ ^ 2 * s) - 8 * (κ * s) - 8 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ κ - 2 by linarith)
      (show (0 : ℝ) ≤ κ * s by linarith)]
  nlinarith

theorem eight_mid {κ s : ℝ} (hκ : 8 ≤ κ) (hlog : Real.log κ ≤ 4 * Real.log 2)
    (hs : 5 * κ ^ 2 ≤ s) :
    4 * ((κ - 1) * (κ + 7) * s) + 16 * κ ^ 2 + 4 ≤ 8 / Real.log κ * (s * s / 2 - κ * s - 1) := by
  have hpos : 0 < Real.log κ := Real.log_pos (by linarith)
  have hL2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hs0 : 0 ≤ s := by nlinarith [sq_nonneg κ]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  have hW0 : 0 ≤ 4 * ((κ - 1) * (κ + 7) * s) + 16 * κ ^ 2 + 4 := by
    have : 0 ≤ (κ - 1) * (κ + 7) * s := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs0
    nlinarith [sq_nonneg κ]
  have h1 := mul_le_mul_of_nonneg_left (show Real.log κ ≤ 14 / 5 by linarith) hW0
  have hC : s * (5 * κ ^ 2) ≤ s * s := mul_le_mul_of_nonneg_left hs hs0
  have hE : 40 ≤ 44 / 5 * κ ^ 2 - 376 / 5 * κ + 392 / 5 := by nlinarith [sq_nonneg (κ - 8)]
  have hF : s * 40 ≤ s * (44 / 5 * κ ^ 2 - 376 / 5 * κ + 392 / 5) :=
    mul_le_mul_of_nonneg_left hE hs0
  nlinarith

theorem eight_core (k : ℕ) (hk : 2 ≤ k) {s a m l : ℝ}
    (hs : (k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 2) ≤ s) (hmq : m + 2 * a = s * s) (hm0 : 0 ≤ m)
    (hmU : m ≤ 2 * (((k : ℝ) - 1) * (s - 1)) + 1) (hl : l = (((k + 5) / 2 : ℕ) : ℝ))
    (ha1 : 1 ≤ a) :
    4 * a * m * (1 + l) + m ^ 2 + 4 * a ≤ 8 / Real.log k * (a * (a - 1)) := by
  have hL2 : Real.log 2 < 1733 / 2500 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hJ0 : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
  obtain h | h | h | h | h | h | h :
      k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ 8 ≤ k := by omega
  · subst h
    have hJn : 1 ≤ Nat.log 2 2 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have hJ : (1 : ℝ) ≤ (Nat.log 2 2 : ℝ) := by exact_mod_cast hJn
    simp only [Nat.cast_ofNat] at hs hmU ⊢
    have hx : 0 ≤ s - 12 := by nlinarith
    have hl' : l = 3 := by rw [hl]; norm_num
    subst hl'
    have hlog : (11 : ℝ) * Real.log 2 ≤ 8 := by linarith
    exact eight_of_small (κ := 2) (c0 := 11) (by norm_num) (by norm_num) hlog (by norm_num) ha1
      hmq hm0 hmU (by nlinarith [mul_nonneg hx hx, pow_nonneg hx 3, pow_nonneg hx 4])
      (by nlinarith [mul_nonneg hx hx])
  · subst h
    have hJn : 1 ≤ Nat.log 2 3 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have hJ : (1 : ℝ) ≤ (Nat.log 2 3 : ℝ) := by exact_mod_cast hJn
    simp only [Nat.cast_ofNat] at hs hmU ⊢
    have hx : 0 ≤ s - 27 := by nlinarith
    have hl' : l = 4 := by rw [hl]; norm_num
    subst hl'
    have hb := log_le_pow_two_mul (show (0 : ℝ) < 3 by norm_num) 2
    norm_num at hb
    have hlog : (7 : ℝ) * Real.log 3 ≤ 8 := by linarith
    exact eight_of_small (κ := 3) (c0 := 7) (by norm_num) (by norm_num) hlog (by norm_num) ha1
      hmq hm0 hmU (by nlinarith [mul_nonneg hx hx, pow_nonneg hx 3, pow_nonneg hx 4])
      (by nlinarith [mul_nonneg hx hx])
  · subst h
    have hJn : 2 ≤ Nat.log 2 4 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have hJ : (2 : ℝ) ≤ (Nat.log 2 4 : ℝ) := by exact_mod_cast hJn
    simp only [Nat.cast_ofNat] at hs hmU ⊢
    have hx : 0 ≤ s - 64 := by nlinarith
    have hl' : l = 4 := by rw [hl]; norm_num
    subst hl'
    have hb := log_le_pow_two_mul (show (0 : ℝ) < 4 by norm_num) 2
    norm_num at hb
    have hlog : (5 : ℝ) * Real.log 4 ≤ 8 := by linarith
    exact eight_of_small (κ := 4) (c0 := 5) (by norm_num) (by norm_num) hlog (by norm_num) ha1
      hmq hm0 hmU (by nlinarith [mul_nonneg hx hx, pow_nonneg hx 3, pow_nonneg hx 4])
      (by nlinarith [mul_nonneg hx hx])
  · subst h
    have hJn : 2 ≤ Nat.log 2 5 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have hJ : (2 : ℝ) ≤ (Nat.log 2 5 : ℝ) := by exact_mod_cast hJn
    simp only [Nat.cast_ofNat] at hs hmU ⊢
    have hx : 0 ≤ s - 100 := by nlinarith
    have hl' : l = 5 := by rw [hl]; norm_num
    subst hl'
    have hb := log_le_pow_two_mul (show (0 : ℝ) < 5 by norm_num) 3
    norm_num at hb
    have hlog : (9 / 2 : ℝ) * Real.log 5 ≤ 8 := by linarith
    exact eight_of_small (κ := 5) (c0 := 9 / 2) (by norm_num) (by norm_num) hlog (by norm_num) ha1
      hmq hm0 hmU (by nlinarith [mul_nonneg hx hx, pow_nonneg hx 3, pow_nonneg hx 4])
      (by nlinarith [mul_nonneg hx hx])
  · subst h
    have hJn : 2 ≤ Nat.log 2 6 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have hJ : (2 : ℝ) ≤ (Nat.log 2 6 : ℝ) := by exact_mod_cast hJn
    simp only [Nat.cast_ofNat] at hs hmU ⊢
    have hx : 0 ≤ s - 144 := by nlinarith
    have hl' : l = 5 := by rw [hl]; norm_num
    subst hl'
    have hb := log_le_pow_two_mul (show (0 : ℝ) < 6 by norm_num) 3
    norm_num at hb
    have hlog : (4 : ℝ) * Real.log 6 ≤ 8 := by linarith
    exact eight_of_small (κ := 6) (c0 := 4) (by norm_num) (by norm_num) hlog (by norm_num) ha1
      hmq hm0 hmU (by nlinarith [mul_nonneg hx hx, pow_nonneg hx 3, pow_nonneg hx 4])
      (by nlinarith [mul_nonneg hx hx])
  · subst h
    have hJn : 2 ≤ Nat.log 2 7 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have hJ : (2 : ℝ) ≤ (Nat.log 2 7 : ℝ) := by exact_mod_cast hJn
    simp only [Nat.cast_ofNat] at hs hmU ⊢
    have hx : 0 ≤ s - 196 := by nlinarith
    have hl' : l = 6 := by rw [hl]; norm_num
    subst hl'
    have hb := log_le_pow_two_mul (show (0 : ℝ) < 7 by norm_num) 3
    norm_num at hb
    have hlog : (4 : ℝ) * Real.log 7 ≤ 8 := by linarith
    exact eight_of_small (κ := 7) (c0 := 4) (by norm_num) (by norm_num) hlog (by norm_num) ha1
      hmq hm0 hmU (by nlinarith [mul_nonneg hx hx, pow_nonneg hx 3, pow_nonneg hx 4])
      (by nlinarith [mul_nonneg hx hx])
  · have hκ8 : (8 : ℝ) ≤ k := by exact_mod_cast h
    have hJn : 3 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    have hJ3 : (3 : ℝ) ≤ (Nat.log 2 k : ℝ) := by exact_mod_cast hJn
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    have hs5 : 5 * (k : ℝ) ^ 2 ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hJ3 hk2]
    have hs4 : 4 * (k : ℝ) ≤ s := by nlinarith
    have hl2 : 2 * l ≤ (k : ℝ) + 5 := by
      have h2 : 2 * ((k + 5) / 2) ≤ k + 5 := Nat.mul_div_le (k + 5) 2
      rw [hl]
      exact_mod_cast h2
    have hl0 : 0 ≤ l := by
      rw [hl]
      positivity
    refine eight_reduce (by linarith) hs4
      (div_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hmq hm0 hmU hl2 hl0 ?_
    rcases le_or_gt 16 (k : ℝ) with h16 | h16
    · have h0 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      have h1 : (k : ℝ) < 2 ^ (Nat.log 2 k + 1) := by exact_mod_cast h0
      have h2 := Real.log_lt_log (by linarith) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      exact eight_large h16 hJ0 h2.le hs
    · have h1 : Real.log k ≤ Real.log ((2 : ℝ) ^ 4) :=
        Real.log_le_log (by linarith) (h16.le.trans_eq (by norm_num))
      rw [Real.log_pow] at h1
      push_cast at h1
      exact eight_mid hκ8 h1 hs5

section

open B0126.LogRatio B0126.LogRatio.Construction Classical

variable {p k : ℕ} [Fact p.Prime]

theorem card_coreEdge_le_eight (hk : 2 ≤ k) :
    ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) : ℝ) ≤
      (3 + 8 / Real.log k) * Fintype.card (Demand p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [card_coreBaseEdge hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have h8 := eight_mul_earlyCount hp hk
  have hM := middleCount_le hp hk
  have hs4 := four_mul_le_baseOrder hp hk
  have hst := sq_mul_log_le_baseOrder (k := k) hp
  have hqe := fieldOrder_eq (p := p) (k := k)
  have hAD := earlyCount_add_degreeBound hp hk
  have hMq : middleCount p k + 2 * earlyCount p k = fieldOrder p k := by
    unfold middleCount lateStart; omega
  have hA1 : 1 ≤ earlyCount p k := by omega
  have hdel : earlyCount p k * (earlyCount p k - 1) * fiberSize p k ≤
      fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have : earlyCount p k * (earlyCount p k - 1) ≤ fieldOrder p k * fieldOrder p k :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  push_cast [Nat.cast_sub hdel, Nat.cast_sub hA1]
  have hs1 : 1 ≤ baseOrder p k := by omega
  have hD : ((degreeBound p k : ℕ) : ℝ) = ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) := by
    unfold degreeBound
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hs1, Nat.cast_one]
  have rM : (middleCount p k : ℝ) ≤ 2 * (degreeBound p k : ℝ) + 1 := by exact_mod_cast hM
  rw [hD] at rM
  have rst : (k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 2) ≤ (baseOrder p k : ℝ) := by
    exact_mod_cast hst
  have rq : (fieldOrder p k : ℝ) = (baseOrder p k : ℝ) * (baseOrder p k : ℝ) := by
    exact_mod_cast hqe
  have rMq : (middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ) = (fieldOrder p k : ℝ) := by
    exact_mod_cast hMq
  have rA1 : (1 : ℝ) ≤ (earlyCount p k : ℝ) := by exact_mod_cast hA1
  have hP := eight_core k hk rst (rMq.trans rq) (Nat.cast_nonneg _) rM
    (l := (pathLength k : ℝ)) rfl rA1
  have hh0 : (0 : ℝ) ≤ (fiberSize p k : ℝ) := Nat.cast_nonneg _
  have key : (fieldOrder p k : ℝ) * (fieldOrder p k : ℝ) +
      4 * (middleCount p k : ℝ) * (earlyCount p k : ℝ) * (pathLength k : ℝ) ≤
      (4 + 8 / Real.log k) * ((earlyCount p k : ℝ) * ((earlyCount p k : ℝ) - 1)) := by
    rw [← rMq]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right key hh0]

theorem fractionalFlowRate_le_eight (hk : 2 ≤ k) :
    (network p k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 8 / Real.log k) / (k + 3)) := by
  unfold B0073.Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ENNReal.ofReal_le_ofReal ?_
  have h1 := flow_mul_le hk hf
  have h2 := card_coreEdge_le_eight (p := p) hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  push_cast at h2
  rw [le_div_iff₀ hk3]
  have h3 : r * (k + 3) * Fintype.card (Demand p k) ≤
      (3 + 8 / Real.log k) * Fintype.card (Demand p k) := by
    rw [mul_assoc]
    exact h1.trans h2
  exact le_of_mul_le_mul_right h3 hH

theorem network_capacity_charZero_eight (hk : 2 ≤ k) (K : Type u) [Field K] [CharZero K] :
    (network p k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 8 / Real.log k) / (k + 3)) := by
  unfold B0073.Network.linearCodingCapacity
  refine iSup₂_le fun m n => iSup₂_le fun hn h => ?_
  have h1 := mul_card_demand_le hk h
  have h2 := card_coreEdge_le_eight (p := p) hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1' : ((k : ℝ) + 3) * (Fintype.card (Demand p k) * m) ≤
      ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) * n := by exact_mod_cast h1
  have hreal : (m : ℝ) ≤ (3 + 8 / Real.log k) / (k + 3) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk3]
    refine le_of_mul_le_mul_left ?_ hH
    calc (Fintype.card (Demand p k) : ℝ) * (m * (k + 3))
        = ((k : ℝ) + 3) * (Fintype.card (Demand p k) * m) := by ring
      _ ≤ _ := h1'
      _ ≤ (3 + 8 / Real.log k) * Fintype.card (Demand p k) * n :=
        mul_le_mul_of_nonneg_right h2 hn'.le
      _ = Fintype.card (Demand p k) * ((3 + 8 / Real.log k) * n) := by ring
  refine ENNReal.div_le_of_le_mul ?_
  have hx : (0 : ℝ) ≤ (3 + 8 / Real.log k) / (k + 3) := by positivity
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast m]
  exact ENNReal.ofReal_le_ofReal hreal

end

section

open B0126.LogRatio

theorem tendsto_ratio_eight {L : ℕ → ℝ} (hlow : ∀ k : ℕ, 2 ≤ k → 4 * (k * Real.log k) ≤ L k)
    (hL : Tendsto (fun k : ℕ => L k / (k * Real.log k)) atTop (𝓝 4)) :
    Tendsto (fun k : ℕ => (3 + 8 / Real.log k) / (k + 3) * (L k / Real.log (L k)))
      atTop (𝓝 12) := by
  have hlog : Tendsto (fun k : ℕ => Real.log (L k) / Real.log k) atTop (𝓝 1) := by
    have h := (((hL.log (by norm_num)).div_atTop tendsto_log_natCast).add
      (tendsto_const_nhds (x := (1 : ℝ)))).add tendsto_log_log_div_log
    rw [zero_add, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hl : 0 < Real.log k := lt_of_lt_of_le (by linarith [half_le_log_two]) (log_two_le_log hk)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkl := mul_pos hk0 hl
    have hu : 0 < L k / (k * Real.log k) :=
      div_pos (lt_of_lt_of_le (by positivity) (hlow k hk)) hkl
    have hLk : L k = L k / (k * Real.log k) * (k * Real.log k) := by field_simp
    conv_rhs => rw [hLk]
    rw [Real.log_mul hu.ne' hkl.ne', Real.log_mul hk0.ne' hl.ne']
    field_simp
    ring
  have h := ((((tendsto_const_nhds (x := (3 : ℝ))).add (tendsto_const_div_log 8)).mul
    (tendsto_natCast_div_add_atTop (3 : ℝ))).mul hL).mul (hlog.inv₀ one_ne_zero)
  have e : (3 + 0) * 1 * 4 * (1 : ℝ)⁻¹ = 12 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hl : 0 < Real.log k := lt_of_lt_of_le (by linarith [half_le_log_two]) (log_two_le_log hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL1 : 1 < L k := by
    have h1 : (1 : ℝ) < 4 * (k * Real.log k) := by
      have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h3 := half_le_log_two
      have h4 := log_two_le_log hk
      nlinarith
    exact h1.trans_le (hlow k hk)
  have hlL : 0 < Real.log (L k) := Real.log_pos hL1
  field_simp

open B0126.LogRatio.Construction in
theorem cor_log_ratio_eight : ∀ p : ℕ, p.Prime → ∃ N : ℕ → B0073.Network,
    Tendsto (fun k : ℕ => Real.log (Fintype.card (N k).V) / (k * Real.log k)) atTop (𝓝 4) ∧
    Tendsto (fun k : ℕ => (3 + 8 / Real.log k) / (k + 3) *
      (Real.log (Fintype.card (N k).V) / Real.log (Real.log (Fintype.card (N k).V))))
      atTop (𝓝 12) ∧
    ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      4 * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
      (∀ (K : Type u) [Field K] [CharP K p],
        (N k).linearCodingCapacity K = 1 ∧ ∃ n, 0 < n ∧ (N k).AchievesRate K n n) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (N k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 8 / Real.log k) / (k + 3))) ∧
      (N k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 8 / Real.log k) / (k + 3)) := by
  intro p hp
  have := Fact.mk hp
  have hL := tendsto_div_mul_log (p := (p : ℝ))
    (L := fun k => Real.log (Fintype.card (network p k).V))
    (fun k hk => log_card_vertex_ge hk) (fun k hk => log_card_vertex_le hk)
  exact ⟨fun k => network p k, hL, tendsto_ratio_eight (fun k hk => log_card_vertex_ge hk) hL,
    fun k hk => ⟨network_isSimple hk, network_connected hk, fun _ => rfl,
      network_hasLeafTerminals, log_card_vertex_ge hk, fun K _ _ => network_capacity_charP hk K,
      fun K _ _ => network_capacity_charZero_eight hk K, fractionalFlowRate_le_eight hk⟩⟩

end

section

open B0083.Network (degreeReduction)
open Classical

theorem card_degreeReduction_bounds {N : B0073.Network} (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hleaf : N.HasLeafTerminals) (hS : Fintype.card N.S + 1 ≤ Fintype.card N.E) :
    Fintype.card N.E ≤ Fintype.card (degreeReduction N).V ∧
      Fintype.card (degreeReduction N).V ≤ 10 * Fintype.card N.E ^ 2 := by
  have h := (card_degreeReduction_eq hloop hleaf).2
  generalize Fintype.card (degreeReduction N).V = V at h ⊢
  generalize Fintype.card N.E = m at h hS ⊢
  generalize Fintype.card N.S = s at h hS ⊢
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * m - 2 * s := ⟨_, rfl⟩
  have hd2 : 2 * s + d = 2 * m := by omega
  have hd1 : 1 ≤ d := by omega
  rw [← hd] at h
  have e1 : 1 + 4 * m ≤ (1 + 4 * m) * d := Nat.le_mul_of_pos_right _ hd1
  have e2 : 2 * s ≤ (1 + 4 * m) * (2 * s) := Nat.le_mul_of_pos_left _ (by omega)
  have e3 : m ≤ m * m := Nat.le_mul_self m
  constructor
  · omega
  · have e4 : (1 + 4 * m) * (2 * s) + (1 + 4 * m) * d = (1 + 4 * m) * (2 * m) := by
      rw [← mul_add, hd2]
    have e5 : (1 + 4 * m) * (2 * m) = 2 * m + 8 * (m * m) := by ring
    rw [sq]
    omega

open B0126.LogRatio B0126.LogRatio.Construction Classical

variable {p k : ℕ} [Fact p.Prime]

theorem logRatio_edge_bounds (hk : 2 ≤ k) :
    Fintype.card (network p k).S + 1 ≤ Fintype.card (network p k).E ∧
      fieldOrder p k ^ (k + 1) ≤ Fintype.card (network p k).E ∧
      Fintype.card (network p k).E ≤ 27 * k * fieldOrder p k ^ (k + 2) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hE : Fintype.card (network p k).E = Fintype.card (CoreBaseEdge p k) +
      Fintype.card (PathIndex p k) * pathLength k + Fintype.card (Demand p k) * 2 := by
    show Fintype.card (Edge p k) = _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hS : Fintype.card (network p k).S = Fintype.card (Demand p k) := rfl
  rw [hE, hS, card_coreBaseEdge hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have h8 := eight_mul_earlyCount hp hk
  have hAD := earlyCount_add_degreeBound hp hk
  have hMq : middleCount p k + 2 * earlyCount p k = fieldOrder p k := by
    unfold middleCount lateStart; omega
  have hq := sixtyfour_le_fieldOrder hp hk
  have hL : pathLength k ≤ k + 5 := by unfold pathLength; omega
  have hh1 := pow_le_fiberSize (p := p) hk
  have hh2 := fiberSize_le (p := p) hk
  have hdel : earlyCount p k * (earlyCount p k - 1) * fiberSize p k ≤
      fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have : earlyCount p k * (earlyCount p k - 1) ≤ fieldOrder p k * fieldOrder p k :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hP : middleCount p k * (2 * fiberSize p k) * 2 * earlyCount p k * pathLength k ≤
      4 * (k + 5) * (fieldOrder p k * (fieldOrder p k * fiberSize p k)) := by
    have hM : middleCount p k ≤ fieldOrder p k := by omega
    have hA : earlyCount p k ≤ fieldOrder p k := by omega
    calc middleCount p k * (2 * fiberSize p k) * 2 * earlyCount p k * pathLength k
        ≤ fieldOrder p k * (2 * fiberSize p k) * 2 * fieldOrder p k * (k + 5) := by gcongr
      _ = 4 * (k + 5) * (fieldOrder p k * (fieldOrder p k * fiberSize p k)) := by ring
  have hX1 : fieldOrder p k ^ (k + 1) ≤ fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have e : fieldOrder p k ^ (k + 1) =
        fieldOrder p k * (fieldOrder p k * fieldOrder p k ^ (k - 1)) := by
      rw [← pow_succ', ← pow_succ']
      congr 1
      omega
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh1)
  have hX2 : fieldOrder p k * (fieldOrder p k * fiberSize p k) ≤ fieldOrder p k ^ (k + 2) := by
    have e : fieldOrder p k ^ (k + 2) = fieldOrder p k * (fieldOrder p k * fieldOrder p k ^ k) := by
      ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh2)
  have hpow : 1 ≤ fieldOrder p k ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  generalize fieldOrder p k * (fieldOrder p k * fiberSize p k) = X at hdel hP hX1 hX2 ⊢
  generalize earlyCount p k * (earlyCount p k - 1) * fiberSize p k = D at hdel ⊢
  generalize middleCount p k * (2 * fiberSize p k) * 2 * earlyCount p k * pathLength k = P at hP ⊢
  have hsum : X - D + P + D * 2 = X + D + P := by omega
  rw [hsum]
  have hk27 : (4 * (k + 5) + 2) * X ≤ 27 * k * fieldOrder p k ^ (k + 2) :=
    Nat.mul_le_mul (by omega) hX2
  refine ⟨by omega, by omega, ?_⟩
  have e : (4 * (k + 5) + 2) * X = 4 * (k + 5) * X + 2 * X := by ring
  omega

end

noncomputable def logRatioSizeFactor (p k : ℕ) : ℝ :=
  (Real.log 10 + 2 * Real.log 27) / Real.log k * ((k : ℝ) + 3)⁻¹ + 18 * ((k : ℝ) + 3)⁻¹ +
    8 * ((k : ℝ) / ((k : ℝ) + 3)) + (4 - 4 * ((k : ℝ) + 3)⁻¹) *
      ((Real.log p + Real.log 6) / Real.log k + Real.log (Real.log k) / Real.log k)

theorem tendsto_logRatioSizeFactor (p : ℕ) :
    Tendsto (fun k : ℕ => (3 + 8 / Real.log k) * logRatioSizeFactor p k - 24) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hF := ((((B0126.LogRatio.tendsto_const_div_log (Real.log 10 + 2 * Real.log 27)).mul
    hinv).add (hinv.const_mul 18)).add
    ((tendsto_natCast_div_add_atTop (3 : ℝ)).const_mul 8)).add
    (((tendsto_const_nhds (x := (4 : ℝ))).sub (hinv.const_mul 4)).mul
      ((B0126.LogRatio.tendsto_const_div_log (Real.log p + Real.log 6)).add
        B0126.LogRatio.tendsto_log_log_div_log))
  have h := (((tendsto_const_nhds (x := (3 : ℝ))).add
    (B0126.LogRatio.tendsto_const_div_log 8)).mul hF).sub (tendsto_const_nhds (x := (24 : ℝ)))
  have e : (3 + 0) * (0 * 0 + 18 * 0 + 8 * 1 + (4 - 4 * 0) * (0 + 0)) - (24 : ℝ) = 0 := by
    norm_num
  rw [e] at h
  exact h

section

open B0083.Network (degreeReduction)
open B0126.LogRatio B0126.LogRatio.Construction Classical

theorem cor_degree_three_log_ratio (p : ℕ) [Fact p.Prime] :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ k, 2 ≤ k →
      (degreeReduction (network p k)).IsSimple ∧
      (∀ v, (Finset.univ.filter fun e => ((degreeReduction (network p k)).ends e).1 = v ∨
        ((degreeReduction (network p k)).ends e).2 = v).card ≤ 3) ∧
      (degreeReduction (network p k)).HasLeafTerminals ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (degreeReduction (network p k)).linearCodingCapacity K ≤
          ENNReal.ofReal ((24 + η k) *
            Real.log (Real.log (Fintype.card (degreeReduction (network p k)).V)) /
              Real.log (Fintype.card (degreeReduction (network p k)).V))) ∧
      (degreeReduction (network p k)).fractionalFlowRate ≤
        ENNReal.ofReal ((24 + η k) *
          Real.log (Real.log (Fintype.card (degreeReduction (network p k)).V)) /
            Real.log (Fintype.card (degreeReduction (network p k)).V)) := by
  refine ⟨fun k => (3 + 8 / Real.log k) * logRatioSizeFactor p k - 24,
    tendsto_logRatioSizeFactor p, fun k hk => ?_⟩
  have hp := (Fact.out : p.Prime).one_lt
  have hloop := (network_isSimple (p := p) hk).1
  have hleaf := network_hasLeafTerminals (p := p) (k := k)
  obtain ⟨hSE, hqE, hE27⟩ := logRatio_edge_bounds (p := p) hk
  obtain ⟨hEV, hV10⟩ := card_degreeReduction_bounds hloop hleaf hSE
  have hq64 := sixtyfour_le_fieldOrder hp hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk : 0 < Real.log k := Real.log_pos (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
  have hq : (64 : ℝ) ≤ fieldOrder p k := by exact_mod_cast hq64
  have hq0 : (0 : ℝ) < fieldOrder p k := by linarith
  have hVq : ((fieldOrder p k : ℝ)) ^ (k + 1) ≤ Fintype.card (degreeReduction (network p k)).V := by
    exact_mod_cast hqE.trans hEV
  have hV0 : (0 : ℝ) < Fintype.card (degreeReduction (network p k)).V :=
    lt_of_lt_of_le (pow_pos hq0 _) hVq
  have hlq : 1 ≤ Real.log (fieldOrder p k) := by
    have h64 : Real.log 64 ≤ Real.log (fieldOrder p k) := Real.log_le_log (by norm_num) hq
    have e : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    linarith
  set ν := Real.log (Fintype.card (degreeReduction (network p k)).V) with hν
  have hνk : (k : ℝ) ≤ ν := by
    have h1 := Real.log_le_log (pow_pos hq0 _) hVq
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_left hlq (show (0 : ℝ) ≤ k + 1 by linarith)]
  have hν0 : 0 < ν := by linarith
  have hVle : (Fintype.card (degreeReduction (network p k)).V : ℝ) ≤
      10 * (27 * (k : ℝ) * (fieldOrder p k : ℝ) ^ (k + 2)) ^ 2 := by
    have h := hV10.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hE27 2))
    exact_mod_cast h
  have hJ0 : (0 : ℝ) < (Nat.log 2 k : ℝ) + 2 := by positivity
  have hY0 : (0 : ℝ) < p * ((k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 2)) :=
    mul_pos (by exact_mod_cast (by omega : 0 < p)) (mul_pos (pow_pos hk0 2) hJ0)
  have hqle : (fieldOrder p k : ℝ) ≤ (p * ((k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 2))) ^ 2 := by
    exact_mod_cast fieldOrder_le (p := p) hk
  have hlogq : Real.log (fieldOrder p k) ≤
      2 * (Real.log p + (2 * Real.log k + Real.log ((Nat.log 2 k : ℝ) + 2))) := by
    have h := Real.log_le_log hq0 hqle
    rw [Real.log_pow, Real.log_mul (by exact_mod_cast (by omega : p ≠ 0))
      (mul_pos (pow_pos hk0 2) hJ0).ne', Real.log_mul (pow_pos hk0 2).ne' hJ0.ne',
      Real.log_pow] at h
    push_cast at h
    linarith
  have hF6 : Real.log ((Nat.log 2 k : ℝ) + 2) ≤ Real.log 6 + Real.log (Real.log k) := by
    rw [← Real.log_mul (by norm_num) hlk.ne']
    exact Real.log_le_log hJ0 (natLog_add_two_le hk)
  have hνU : ν ≤ (Real.log 10 + 2 * Real.log 27) + 18 * Real.log k +
      8 * (k * Real.log k) + (4 * k + 8) * ((Real.log p + Real.log 6) + Real.log (Real.log k)) := by
    have h := Real.log_le_log hV0 hVle
    rw [Real.log_mul (by norm_num) (pow_pos (mul_pos (mul_pos (by norm_num) hk0)
      (pow_pos hq0 _)) 2).ne', Real.log_pow, Real.log_mul (mul_pos (by norm_num) hk0).ne'
      (pow_pos hq0 _).ne', Real.log_mul (by norm_num) hk0.ne', Real.log_pow] at h
    push_cast at h
    have h2 := mul_le_mul_of_nonneg_left (hlogq.trans (by linarith [hF6] :
      2 * (Real.log p + (2 * Real.log k + Real.log ((Nat.log 2 k : ℝ) + 2))) ≤
        2 * (Real.log p + (2 * Real.log k + (Real.log 6 + Real.log (Real.log k))))))
      (show (0 : ℝ) ≤ (k : ℝ) + 2 by linarith)
    rw [← hν] at h
    nlinarith
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by linarith
  have hk3' : (k : ℝ) + 3 ≠ 0 := hk3.ne'
  have hlk0 : Real.log k ≠ 0 := hlk.ne'
  have hFeq : logRatioSizeFactor p k * ((k : ℝ) + 3) * Real.log k =
      (Real.log 10 + 2 * Real.log 27) + 18 * Real.log k + 8 * (k * Real.log k) +
        (4 * k + 8) * ((Real.log p + Real.log 6) + Real.log (Real.log k)) := by
    unfold logRatioSizeFactor
    field_simp
    ring
  have hF0 : 0 < logRatioSizeFactor p k := by
    have h : 0 < logRatioSizeFactor p k * (((k : ℝ) + 3) * Real.log k) := by
      rw [← mul_assoc, hFeq]
      linarith
    exact pos_of_mul_pos_left h (mul_pos hk3 hlk).le
  have hc0 : 0 ≤ 3 + 8 / Real.log k := by
    have := div_nonneg (show (0 : ℝ) ≤ 8 by norm_num) hlk.le
    linarith
  have hB : (3 + 8 / Real.log k) / (k + 3) ≤
      (3 + 8 / Real.log k) * logRatioSizeFactor p k * Real.log ν / ν := by
    rw [le_div_iff₀ hν0]
    have hB0 : 0 ≤ (3 + 8 / Real.log k) / (k + 3) := div_nonneg hc0 hk3.le
    calc (3 + 8 / Real.log k) / (k + 3) * ν
        ≤ (3 + 8 / Real.log k) / (k + 3) *
          (logRatioSizeFactor p k * ((k : ℝ) + 3) * Real.log k) :=
          mul_le_mul_of_nonneg_left (hνU.trans_eq hFeq.symm) hB0
      _ = (3 + 8 / Real.log k) * logRatioSizeFactor p k * Real.log k := by
          rw [div_mul_eq_mul_div, div_eq_iff hk3']
          ring
      _ ≤ (3 + 8 / Real.log k) * logRatioSizeFactor p k * Real.log ν :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hk0 hνk) (mul_nonneg hc0 hF0.le)
  have e24 : ∀ x : ℝ, 24 + (x - 24) = x := fun x => by ring
  have hR : ENNReal.ofReal ((3 + 8 / Real.log k) / (k + 3)) ≤
      ENNReal.ofReal ((24 + ((3 + 8 / Real.log k) * logRatioSizeFactor p k - 24)) *
        Real.log ν / ν) := by
    rw [e24]
    exact ENNReal.ofReal_le_ofReal hB
  refine ⟨B0083.Network.degreeReduction_isSimple (network_isSimple hk),
    fun v => by convert B0083.Network.degreeReduction_degree_le_three hleaf v,
    B0083.Network.degreeReduction_hasLeafTerminals hleaf, fun K _ _ => ?_, ?_⟩
  · exact (B0083.Network.linearCodingCapacity_degreeReduction_le (fun _ => rfl) K).trans
      ((network_capacity_charZero_eight hk K).trans hR)
  · exact (B0083.Network.fractionalFlowRate_degreeReduction_le (fun _ => rfl)).trans
      ((fractionalFlowRate_le_eight hk).trans hR)

end

end P0017Scalar
