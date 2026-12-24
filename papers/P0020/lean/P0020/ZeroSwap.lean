module

public import P0020.Costs

@[expose] public section

namespace P0020

open Matrix B0059.Statements
open scoped Kronecker ENNReal

theorem cor_zero_swap_cost (d k : ℕ) (hd : 1 ≤ d) :
    cost IsLOCCChannel (zeroSwapChannel d k) ≤ ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k - 1) ∧
      (d : ℝ≥0∞) ^ (2 * k) ≤ cost IsLOStar (zeroSwapChannel d k) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨m, c, Λ, hΛ, hdec, hsum⟩ := B0059.zeroSwap_upper (d := d) k
  refine ⟨?_, ?_⟩
  · have h := cost_le (N := zeroSwapChannel d k) m c Λ hΛ hdec
    rwa [hsum] at h
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    exact le_cost fun m c G hG hdec => B0059.zeroSwap_lower d k m c G hG hdec

theorem bounds_nat (d k : ℕ) (hd : 1 ≤ d) :
    2 * (4 * d) ^ k ≤ d ^ (2 * k) ↔ 2 * 4 ^ k ≤ d ^ k := by
  have hpos : 0 < d ^ k := pow_pos hd k
  rw [mul_pow, two_mul k, pow_add, ← mul_assoc]
  exact ⟨fun h => le_of_mul_le_mul_right h hpos, fun h => Nat.mul_le_mul h le_rfl⟩

theorem cor_bounds_cross (d k : ℕ) (hd : 1 ≤ d) :
    2 * (4 * (d : ℝ)) ^ k - 1 < (d : ℝ) ^ (2 * k) ↔ 2 * 4 ^ k ≤ d ^ k := by
  rw [← bounds_nat d k hd]
  constructor
  · intro h
    have h' : ((2 * (4 * d) ^ k : ℕ) : ℝ) < ((d ^ (2 * k) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.lt_add_one_iff.mp (Nat.cast_lt.mp h')
  · intro h
    have h' : ((2 * (4 * d) ^ k : ℕ) : ℝ) ≤ ((d ^ (2 * k) : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'
    linarith

theorem cor_cross_one (d : ℕ) (hd : 1 ≤ d) :
    2 * (4 * (d : ℝ)) - 1 < (d : ℝ) ^ 2 ↔ 8 ≤ d := by
  have h := cor_bounds_cross d 1 hd
  rw [pow_one, pow_one, pow_one, mul_one] at h
  rw [h]

theorem cor_cross_two (d : ℕ) (hd : 1 ≤ d) :
    2 * (4 * (d : ℝ)) ^ 2 - 1 < (d : ℝ) ^ 4 ↔ 6 ≤ d := by
  rw [show (d : ℝ) ^ 4 = (d : ℝ) ^ (2 * 2) from rfl, cor_bounds_cross d 2 hd]
  constructor
  · intro h
    by_contra hc
    have h1 : d ^ 2 ≤ 5 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · intro h
    have h1 : 6 ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left h 2
    omega

theorem cor_cross_three (d : ℕ) (hd : 1 ≤ d) :
    2 * (4 * (d : ℝ)) ^ 3 - 1 < (d : ℝ) ^ 6 ↔ 6 ≤ d := by
  rw [show (d : ℝ) ^ 6 = (d : ℝ) ^ (2 * 3) from rfl, cor_bounds_cross d 3 hd]
  constructor
  · intro h
    by_contra hc
    have h1 : d ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · intro h
    have h1 : 6 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left h 3
    omega

theorem cor_cross_ge_four (d k : ℕ) (hd : 1 ≤ d) (hk : 4 ≤ k) :
    2 * (4 * (d : ℝ)) ^ k - 1 < (d : ℝ) ^ (2 * k) ↔ 5 ≤ d := by
  rw [cor_bounds_cross d k hd]
  constructor
  · intro h
    by_contra hc
    have h1 : d ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 0 < 4 ^ k := pow_pos (by norm_num) k
    omega
  · intro h
    have key : 2 * 4 ^ k ≤ 5 ^ k := by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n _ ih =>
        rw [pow_succ, pow_succ]
        omega
    exact key.trans (Nat.pow_le_pow_left h k)

theorem cor_cross_eventually (d : ℕ) (hd : 1 ≤ d) :
    (∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 * (4 * (d : ℝ)) ^ k - 1 < (d : ℝ) ^ (2 * k)) ↔ 5 ≤ d := by
  constructor
  · rintro ⟨K, hK⟩
    exact (cor_cross_ge_four d (max K 4) hd (le_max_right K 4)).1 (hK _ (le_max_left K 4))
  · intro h
    exact ⟨4, fun k hk => (cor_cross_ge_four d k hd hk).2 h⟩

theorem ratio_of_bound (d k : ℕ) (hd : 1 ≤ d) (m : ℝ) (hm : 0 ≤ m)
    (h : 2 * m * 4 ^ k ≤ (d : ℝ) ^ k) :
    ENNReal.ofReal m * cost IsLOCCChannel (zeroSwapChannel d k) ≤
      cost IsLOStar (zeroSwapChannel d k) := by
  obtain ⟨hup, hlow⟩ := cor_zero_swap_cost d k hd
  have hdk : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
  have hreal : m * (2 * (4 * (d : ℝ)) ^ k - 1) ≤ (d : ℝ) ^ (2 * k) := by
    have e1 : (d : ℝ) ^ (2 * k) = (d : ℝ) ^ k * (d : ℝ) ^ k := by rw [two_mul, pow_add]
    have e2 : (4 * (d : ℝ)) ^ k = 4 ^ k * (d : ℝ) ^ k := mul_pow _ _ _
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right h hdk]
  calc ENNReal.ofReal m * cost IsLOCCChannel (zeroSwapChannel d k)
      ≤ ENNReal.ofReal m * ENNReal.ofReal (2 * (4 * (d : ℝ)) ^ k - 1) := by gcongr
    _ = ENNReal.ofReal (m * (2 * (4 * (d : ℝ)) ^ k - 1)) := (ENNReal.ofReal_mul hm).symm
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ (2 * k)) := ENNReal.ofReal_le_ofReal hreal
    _ = (d : ℝ≥0∞) ^ (2 * k) := by
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
    _ ≤ cost IsLOStar (zeroSwapChannel d k) := hlow

theorem cor_ratio_unbounded_dim (k : ℕ) (hk : 1 ≤ k) (M : ℝ≥0∞) (hM : M ≠ ⊤) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      M * cost IsLOCCChannel (zeroSwapChannel d k) ≤ cost IsLOStar (zeroSwapChannel d k) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * M.toReal * 4 ^ k)
  refine ⟨n + 1, fun d hd => ?_⟩
  rw [← ENNReal.ofReal_toReal hM]
  refine ratio_of_bound d k (by omega) M.toReal ENNReal.toReal_nonneg ?_
  have h1 : (n : ℝ) ≤ d := by exact_mod_cast (by omega : n ≤ d)
  have h2 : (d : ℝ) ≤ (d : ℝ) ^ k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) d
  linarith

theorem cor_ratio_unbounded_copies (d : ℕ) (hd : 5 ≤ d) (M : ℝ≥0∞) (hM : M ≠ ⊤) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      M * cost IsLOCCChannel (zeroSwapChannel d k) ≤ cost IsLOStar (zeroSwapChannel d k) := by
  have h5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : (1 : ℝ) < (d : ℝ) / 4 := (one_lt_div (by norm_num)).2 (by linarith)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * M.toReal) hq
  refine ⟨K, fun k hk => ?_⟩
  rw [← ENNReal.ofReal_toReal hM]
  refine ratio_of_bound d k (by omega) M.toReal ENNReal.toReal_nonneg ?_
  have h1 : ((d : ℝ) / 4) ^ K ≤ ((d : ℝ) / 4) ^ k := pow_le_pow_right₀ hq.le hk
  have h2 : (d : ℝ) ^ k = ((d : ℝ) / 4) ^ k * 4 ^ k := by
    rw [← mul_pow, div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [h2]
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  exact mul_le_mul_of_nonneg_right (hK.trans_le h1).le h4.le

theorem zeroSwapPower_zero_dim (k : ℕ) : zeroSwapPower 0 k = 1 := by
  have h : ∀ x y : Fin (0 + 1), x = y := fun x y =>
    Fin.ext ((Nat.lt_one_iff.mp x.isLt).trans (Nat.lt_one_iff.mp y.isLt).symm)
  ext p q
  have hpq : p = q := Prod.ext (funext fun _ => h _ _) (funext fun _ => h _ _)
  subst hpq
  rw [Matrix.one_apply_eq]
  exact Finset.prod_eq_one fun _ _ => ite_eq_left (Prod.ext (h _ _) (h _ _))

theorem zeroSwapPower_zero_copies (d : ℕ) : zeroSwapPower d 0 = 1 := by
  ext p q
  have hpq : p = q := Prod.ext (funext fun c => c.elim0) (funext fun c => c.elim0)
  subst hpq
  rw [Matrix.one_apply_eq]
  exact Fin.prod_univ_zero _

theorem cor_zero_swap_dim_zero (k : ℕ) (hk : 1 ≤ k) :
    zeroSwapChannel 0 k = (fun X => X) ∧ ((0 : ℕ) : ℝ) ^ (2 * k) = 0 := by
  refine ⟨?_, ?_⟩
  · funext X
    simp only [zeroSwapChannel, zeroSwapPower_zero_dim, conjTranspose_one, one_mul, mul_one]
  · rw [Nat.cast_zero]
    exact zero_pow (by omega)

theorem cor_zero_swap_copies_zero (d : ℕ) (hd : 1 ≤ d) :
    zeroSwapChannel d 0 = (fun X => X) ∧ (d : ℝ) ^ (2 * 0) = 1 ∧
      2 * (4 * (d : ℝ)) ^ 0 - 1 = 1 ∧ cost IsLOCCChannel (zeroSwapChannel d 0) ≤ 1 ∧
      1 ≤ cost IsLOStar (zeroSwapChannel d 0) := by
  obtain ⟨hup, hlow⟩ := cor_zero_swap_cost d 0 hd
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_⟩
  · funext X
    simp only [zeroSwapChannel, zeroSwapPower_zero_copies, conjTranspose_one, one_mul, mul_one]
  · refine hup.trans (le_of_eq ?_)
    norm_num
  · refine le_trans (le_of_eq ?_) hlow
    norm_num

end P0020
