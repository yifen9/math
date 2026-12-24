module

public import P0020Product.Costs
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace P0020Product

open B0076 B0076.Statements Filter
open B0059.Statements (Op IsLOStar IsLOCCChannel TensorIndex zeroSwapPower)
open scoped ENNReal Matrix

def zeroSwapChannel (d k : ℕ) : Op (TensorIndex d k × TensorIndex d k) :=
  fun X => zeroSwapPower d k * X * (zeroSwapPower d k)ᴴ

theorem cost_loStar_zeroSwapChannel_ge (d k : ℕ) :
    (d : ℝ≥0∞) ^ (2 * k) ≤ cost IsLOStar (zeroSwapChannel d k) := by
  unfold cost
  refine le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun h => ?_
  have h1 := B0059.zeroSwap_lower d k m c G h.1 h.2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h1

theorem cost_locc_zeroSwapChannel_le (d k : ℕ) [NeZero d] :
    cost IsLOCCChannel (zeroSwapChannel d k) ≤ ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k - 1) := by
  obtain ⟨m, c, Λ, hΛ, hdec, hsum⟩ := B0059.zeroSwap_upper (d := d) k
  exact cost_le_of_hasDecomposition ⟨m, c, Λ, hΛ, hdec, le_of_eq hsum⟩

theorem cor_zeroSwap_costs (d k : ℕ) (hd : 1 ≤ d) :
    cost IsLOCCChannel (zeroSwapChannel d k) ≤ ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k - 1) ∧
      (d : ℝ≥0∞) ^ (2 * k) ≤ cost IsLOStar (zeroSwapChannel d k) := by
  have : NeZero d := ⟨by omega⟩
  exact ⟨cost_locc_zeroSwapChannel_le d k, cost_loStar_zeroSwapChannel_ge d k⟩

theorem cor_zeroSwap_sepStar (d k : ℕ) :
    (d : ℝ≥0∞) ^ (2 * k) ≤ 32 * ((d : ℝ≥0∞) + 1) ^ k * cost IsSEPStar (zeroSwapChannel d k) ∧
      cost IsSEPStar (zeroSwapChannel d k) ≤ cost IsLOCCChannel (zeroSwapChannel d k) := by
  have hcard : Fintype.card (TensorIndex d k) = (d + 1) ^ k := by simp
  have h := thm_product_cost_bound (TensorIndex d k) (TensorIndex d k) (TensorIndex d k)
    (TensorIndex d k) (zeroSwapChannel d k)
  rw [hcard] at h
  push_cast at h
  have hc := cor_cost_order (zeroSwapChannel d k)
  refine ⟨?_, hc.2⟩
  calc (d : ℝ≥0∞) ^ (2 * k) ≤ cost IsLOStar (zeroSwapChannel d k) :=
        cost_loStar_zeroSwapChannel_ge d k
    _ ≤ cost IsSignedLO (zeroSwapChannel d k) := hc.1
    _ ≤ 16 * (((d : ℝ≥0∞) + 1) ^ k + ((d : ℝ≥0∞) + 1) ^ k) *
          cost IsSEPStar (zeroSwapChannel d k) := h
    _ = 32 * ((d : ℝ≥0∞) + 1) ^ k * cost IsSEPStar (zeroSwapChannel d k) := by ring

theorem zeroSwap_bounds_nat (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    2 * (4 * d) ^ k ≤ d ^ (2 * k) ↔ 8 ≤ d ∨ (6 ≤ d ∧ 2 ≤ k) ∨ (d = 5 ∧ 4 ≤ k) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    rcases Nat.lt_or_ge d 5 with h5 | h5
    · have e1 : d ^ (2 * k) ≤ (4 * d) ^ k := by
        rw [pow_mul]
        refine Nat.pow_le_pow_left ?_ k
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by omega) (Nat.zero_le d)
      have e2 : 0 < (4 * d) ^ k := pow_pos (by omega) k
      omega
    · interval_cases d
      · have hk' : k < 4 := h3 rfl
        interval_cases k <;> norm_num at h
      · have hk' : k < 2 := h2 (by norm_num)
        interval_cases k
        norm_num at h
      · have hk' : k < 2 := h2 (by norm_num)
        interval_cases k
        norm_num at h
  · rintro (h8 | ⟨h6, hk2⟩ | ⟨hd5, hk4⟩)
    · have e1 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have e2 : 2 * (4 * d) ≤ d ^ 2 := by
        rw [sq]
        calc 2 * (4 * d) = 8 * d := by ring
          _ ≤ d * d := mul_le_mul_of_nonneg_right h8 (Nat.zero_le d)
      calc 2 * (4 * d) ^ k ≤ 2 ^ k * (4 * d) ^ k :=
            mul_le_mul_of_nonneg_right e1 (Nat.zero_le _)
        _ = (2 * (4 * d)) ^ k := (mul_pow 2 (4 * d) k).symm
        _ ≤ (d ^ 2) ^ k := Nat.pow_le_pow_left e2 k
        _ = d ^ (2 * k) := (pow_mul d 2 k).symm
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have e1 : (4 * d) ^ j ≤ (d ^ 2) ^ j := by
        refine Nat.pow_le_pow_left ?_ j
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by omega) (Nat.zero_le d)
      have e2 : 2 * (4 * d) ^ 2 ≤ (d ^ 2) ^ 2 := by
        have e3 : 32 ≤ d ^ 2 := by nlinarith
        calc 2 * (4 * d) ^ 2 = 32 * d ^ 2 := by ring
          _ ≤ d ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_right e3 (Nat.zero_le _)
          _ = (d ^ 2) ^ 2 := by ring
      calc 2 * (4 * d) ^ (j + 2) = (4 * d) ^ j * (2 * (4 * d) ^ 2) := by ring
        _ ≤ (d ^ 2) ^ j * (d ^ 2) ^ 2 := Nat.mul_le_mul e1 e2
        _ = d ^ (2 * (j + 2)) := by ring
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      have e1 : (4 * d) ^ j ≤ (d ^ 2) ^ j := by
        refine Nat.pow_le_pow_left ?_ j
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by omega) (Nat.zero_le d)
      have e2 : 2 * (4 * d) ^ 4 ≤ (d ^ 2) ^ 4 := by
        subst hd5
        norm_num
      calc 2 * (4 * d) ^ (j + 4) = (4 * d) ^ j * (2 * (4 * d) ^ 4) := by ring
        _ ≤ (d ^ 2) ^ j * (d ^ 2) ^ 4 := Nat.mul_le_mul e1 e2
        _ = d ^ (2 * (j + 4)) := by ring

theorem cor_zeroSwap_bounds_separate (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    2 * (4 * (d : ℝ)) ^ k - 1 < (d : ℝ) ^ (2 * k) ↔
      8 ≤ d ∨ (6 ≤ d ∧ 2 ≤ k) ∨ (d = 5 ∧ 4 ≤ k) := by
  rw [← zeroSwap_bounds_nat d k hd hk]
  constructor
  · intro h
    have h' : ((2 * (4 * d) ^ k : ℕ) : ℝ) < ((d ^ (2 * k) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h'' := Nat.cast_lt.mp h'
    omega
  · intro h
    have h' : ((2 * (4 * d) ^ k : ℕ) : ℝ) ≤ ((d ^ (2 * k) : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'
    linarith

theorem cor_zeroSwap_cost_separation (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h : 8 ≤ d ∨ (6 ≤ d ∧ 2 ≤ k) ∨ (d = 5 ∧ 4 ≤ k)) :
    cost IsLOCCChannel (zeroSwapChannel d k) < cost IsLOStar (zeroSwapChannel d k) := by
  have : NeZero d := ⟨by omega⟩
  have hr := (cor_zeroSwap_bounds_separate d k hd hk).mpr h
  calc cost IsLOCCChannel (zeroSwapChannel d k)
      ≤ ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k - 1) := cost_locc_zeroSwapChannel_le d k
    _ < ENNReal.ofReal ((d : ℝ) ^ (2 * k)) :=
        (ENNReal.ofReal_lt_ofReal_iff (pow_pos (Nat.cast_pos.mpr (by omega)) _)).mpr hr
    _ = (d : ℝ≥0∞) ^ (2 * k) := by
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ cost IsLOStar (zeroSwapChannel d k) := cost_loStar_zeroSwapChannel_ge d k

theorem ratio_large_d (k : ℕ) (hk : 1 ≤ k) (M : ℝ) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    M * (2 * (4 * (d : ℝ)) ^ k - 1) ≤ (d : ℝ) ^ (2 * k) := by
  refine ⟨⌈2 * 4 ^ k * M⌉₊ + 1, fun d hd => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdM : 2 * 4 ^ k * M ≤ d := by
    have h1 := Nat.le_ceil (2 * 4 ^ k * M)
    have h2 : ((⌈2 * 4 ^ k * M⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at h2
    linarith
  have hpk : (d : ℝ) ≤ (d : ℝ) ^ k := le_self_pow₀ hd1 (by omega)
  have hx : (1 : ℝ) ≤ (4 * (d : ℝ)) ^ k := one_le_pow₀ (by linarith)
  have hy : (0 : ℝ) ≤ (d : ℝ) ^ (2 * k) := by positivity
  rcases le_or_gt M 0 with hM | hM
  · nlinarith [mul_nonneg (neg_nonneg.mpr hM) (by linarith : (0 : ℝ) ≤ 2 * (4 * (d : ℝ)) ^ k - 1)]
  · calc M * (2 * (4 * (d : ℝ)) ^ k - 1) ≤ M * (2 * (4 * (d : ℝ)) ^ k) := by nlinarith
      _ = (2 * 4 ^ k * M) * (d : ℝ) ^ k := by rw [mul_pow]; ring
      _ ≤ (d : ℝ) * (d : ℝ) ^ k := by gcongr
      _ ≤ (d : ℝ) ^ k * (d : ℝ) ^ k := by gcongr
      _ = (d : ℝ) ^ (2 * k) := by ring

theorem ratio_large_k (d : ℕ) (hd : 5 ≤ d) (M : ℝ) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    M * (2 * (4 * (d : ℝ)) ^ k - 1) ≤ (d : ℝ) ^ (2 * k) := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : (1 : ℝ) < (d : ℝ) / 4 := by linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop (2 * M))
  refine ⟨k₀, fun k hk => ?_⟩
  have h1 : 2 * M ≤ ((d : ℝ) / 4) ^ k := hk₀ k hk
  have hx : (1 : ℝ) ≤ (4 * (d : ℝ)) ^ k := one_le_pow₀ (by linarith)
  have hy : (0 : ℝ) ≤ ((d : ℝ) / 4) ^ k * (4 * (d : ℝ)) ^ k := by positivity
  have e : ((d : ℝ) / 4) ^ k * (4 * (d : ℝ)) ^ k = (d : ℝ) ^ (2 * k) := by
    rw [← mul_pow, show (d : ℝ) / 4 * (4 * d) = (d : ℝ) ^ 2 by ring, ← pow_mul]
  rw [← e]
  rcases le_or_gt M 0 with hM | hM
  · nlinarith [mul_nonneg (neg_nonneg.mpr hM) (by linarith : (0 : ℝ) ≤ 2 * (4 * (d : ℝ)) ^ k - 1)]
  · nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (4 * (d : ℝ)) ^ k)]

theorem scaled_cost_le (d k : ℕ) (hd : 1 ≤ d) (M : ℝ)
    (h : M * (2 * (4 * (d : ℝ)) ^ k - 1) ≤ (d : ℝ) ^ (2 * k)) :
    ENNReal.ofReal M * cost IsLOCCChannel (zeroSwapChannel d k) ≤
      cost IsLOStar (zeroSwapChannel d k) := by
  have : NeZero d := ⟨by omega⟩
  rcases le_or_gt M 0 with hM | hM
  · rw [ENNReal.ofReal_of_nonpos hM, zero_mul]
    exact zero_le
  calc ENNReal.ofReal M * cost IsLOCCChannel (zeroSwapChannel d k)
      ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k - 1) :=
        mul_le_mul_of_nonneg_left (cost_locc_zeroSwapChannel_le d k) zero_le
    _ = ENNReal.ofReal (M * (2 * (4 * (d : ℝ)) ^ k - 1)) := (ENNReal.ofReal_mul hM.le).symm
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ (2 * k)) := ENNReal.ofReal_le_ofReal h
    _ = (d : ℝ≥0∞) ^ (2 * k) := by
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ cost IsLOStar (zeroSwapChannel d k) := cost_loStar_zeroSwapChannel_ge d k

theorem cor_zeroSwap_ratio_unbounded :
    (∀ k : ℕ, 1 ≤ k → ∀ M : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ENNReal.ofReal M * cost IsLOCCChannel (zeroSwapChannel d k) ≤
        cost IsLOStar (zeroSwapChannel d k)) ∧
    (∀ d : ℕ, 5 ≤ d → ∀ M : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ENNReal.ofReal M * cost IsLOCCChannel (zeroSwapChannel d k) ≤
        cost IsLOStar (zeroSwapChannel d k)) := by
  refine ⟨fun k hk M => ?_, fun d hd M => ?_⟩
  · obtain ⟨d₀, h⟩ := ratio_large_d k hk M
    exact ⟨d₀ + 1, fun d hd => scaled_cost_le d k (by omega) M (h d (by omega))⟩
  · obtain ⟨k₀, h⟩ := ratio_large_k d hd M
    exact ⟨k₀, fun k hk => scaled_cost_le d k (by omega) M (h k hk)⟩

theorem cor_max_ratio (d : ℕ) (hd : 1 ≤ d) :
    ENNReal.ofReal ((d : ℝ) ^ 2 / (8 * d - 1)) ≤
        maxCostRatio (TensorIndex d 1) (TensorIndex d 1) ∧
      maxCostRatio (TensorIndex d 1) (TensorIndex d 1) ≤ 32 * ((d : ℝ≥0∞) + 1) := by
  obtain ⟨hup, hlo⟩ := thm_local_cost_ratio.2 d hd
  have hcard : Fintype.card (TensorIndex d 1) = d + 1 := by simp
  have hgen := thm_local_cost_ratio.1 (TensorIndex d 1) (TensorIndex d 1)
    (swapWithBasisZeroChannel d)
  have hd' : (0 : ℝ) < 8 * d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h0 : cost IsLOCCChannel (swapWithBasisZeroChannel d) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hgen
    have hpos : (0 : ℝ≥0∞) < (d : ℝ≥0∞) ^ 2 :=
      ENNReal.pow_pos (by exact_mod_cast (show 0 < d by omega)) 2
    exact absurd (hlo.trans hgen) (not_le.mpr hpos)
  have htop : cost IsLOCCChannel (swapWithBasisZeroChannel d) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  refine ⟨?_, ?_⟩
  · unfold maxCostRatio
    refine le_iSup_of_le (swapWithBasisZeroChannel d)
      (le_iSup_of_le h0 (le_iSup_of_le htop ?_))
    rw [ENNReal.ofReal_div_of_pos hd', ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact ENNReal.div_le_div hlo hup
  · calc maxCostRatio (TensorIndex d 1) (TensorIndex d 1)
        ≤ 16 * ((Fintype.card (TensorIndex d 1) : ℝ≥0∞) + Fintype.card (TensorIndex d 1)) :=
          maxCostRatio_le _ _
      _ = 32 * ((d : ℝ≥0∞) + 1) := by
          rw [hcard]
          push_cast
          ring

end P0020Product
