module

public import P0019Cost.Corollaries

@[expose] public section

namespace P0019Cost

open B0077 B0150 Matrix Finset

open scoped Matrix.Norms.Frobenius

theorem pow_self_le_three_pow_mul_factorial (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : (r : ℝ) ^ r / r.factorial ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
  rw [div_le_iff₀ hf] at h1
  have h2 : Real.exp r ≤ 3 ^ r := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) r
  have h3 : (r : ℝ) ^ r ≤ 3 ^ r * r.factorial :=
    h1.trans (mul_le_mul_of_nonneg_right h2 hf.le)
  exact_mod_cast h3

theorem pow_mul_pow_le_factorial_sq {r : ℕ} (hr : 2 ^ 40 ≤ r) :
    r ^ r * (2 ^ (32 * r + 32) * r ^ 160) ≤ r.factorial * r.factorial := by
  have hr' : 6432 ≤ r := le_trans (by norm_num) hr
  have h160 : 160 ≤ r := by omega
  have h1 : r ^ r ≤ 2 ^ (2 * r) * r.factorial := by
    have h34 : 3 ^ r ≤ 2 ^ (2 * r) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) r
    exact (pow_self_le_three_pow_mul_factorial r).trans (Nat.mul_le_mul h34 le_rfl)
  have hA : 2 ^ (36 * r + 32) * r ^ 160 ≤ r ^ r := by
    calc 2 ^ (36 * r + 32) * r ^ 160 ≤ 2 ^ (40 * (r - 160)) * r ^ 160 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl
      _ = (2 ^ 40) ^ (r - 160) * r ^ 160 := by rw [pow_mul]
      _ ≤ r ^ (r - 160) * r ^ 160 := Nat.mul_le_mul (Nat.pow_le_pow_left hr _) le_rfl
      _ = r ^ r := by rw [← pow_add, Nat.sub_add_cancel h160]
  have hB : r ^ r * (2 ^ (32 * r + 32) * r ^ 160) * 2 ^ (4 * r) ≤
      r.factorial * r.factorial * 2 ^ (4 * r) := by
    calc r ^ r * (2 ^ (32 * r + 32) * r ^ 160) * 2 ^ (4 * r) =
        r ^ r * (2 ^ (36 * r + 32) * r ^ 160) := by ring
      _ ≤ r ^ r * r ^ r := Nat.mul_le_mul le_rfl hA
      _ ≤ (2 ^ (2 * r) * r.factorial) * (2 ^ (2 * r) * r.factorial) := Nat.mul_le_mul h1 h1
      _ = r.factorial * r.factorial * 2 ^ (4 * r) := by ring
  exact Nat.le_of_mul_le_mul_right hB (pow_pos (by norm_num) _)

theorem rpow_le_cost {r : ℕ} (hr : 2 ^ 40 ≤ r) :
    (r : ℝ) ^ ((r : ℝ) / 32) ≤ (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from lt_of_lt_of_le (by norm_num) hr)
  have hpos : (0 : ℝ) < 2 ^ (r + 1) * (r : ℝ) ^ 5 := mul_pos (by positivity) (pow_pos hr0 5)
  rw [le_div_iff₀ hpos]
  have hnat := pow_mul_pow_le_factorial_sq hr
  have eA : ((r : ℝ) ^ ((r : ℝ) / 32)) ^ (32 : ℕ) = (r : ℝ) ^ r := by
    rw [← Real.rpow_natCast ((r : ℝ) ^ ((r : ℝ) / 32)) 32, ← Real.rpow_mul hr0.le,
      show (r : ℝ) / 32 * ((32 : ℕ) : ℝ) = ((r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have eB : ((r.factorial : ℝ) ^ (1 / 16 : ℝ)) ^ (32 : ℕ) = (r.factorial : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((r.factorial : ℝ) ^ (1 / 16 : ℝ)) 32,
      ← Real.rpow_mul (Nat.cast_nonneg _),
      show (1 / 16 : ℝ) * ((32 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hreal : ((r : ℝ) ^ ((r : ℝ) / 32) * (2 ^ (r + 1) * (r : ℝ) ^ 5)) ^ (32 : ℕ) ≤
      ((r.factorial : ℝ) ^ (1 / 16 : ℝ)) ^ (32 : ℕ) := by
    rw [mul_pow, eA, eB]
    have h3 : ((r ^ r * (2 ^ (32 * r + 32) * r ^ 160) : ℕ) : ℝ) ≤
        ((r.factorial * r.factorial : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h3
    calc (r : ℝ) ^ r * (2 ^ (r + 1) * (r : ℝ) ^ 5) ^ 32 =
        (r : ℝ) ^ r * (2 ^ (32 * r + 32) * (r : ℝ) ^ 160) := by ring
      _ ≤ (r.factorial : ℝ) * r.factorial := h3
      _ = (r.factorial : ℝ) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hreal

theorem cor_cost_asymptotic_explicit {r : ℕ} (hr : 2 ^ 40 ≤ r) :
    (2 : ℝ) ^ (1 / 32 * r * Real.logb 2 r) ≤
      (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from lt_of_lt_of_le (by norm_num) hr)
  have e : (2 : ℝ) ^ (1 / 32 * r * Real.logb 2 r) = (r : ℝ) ^ ((r : ℝ) / 32) := by
    rw [show (1 / 32 * r * Real.logb 2 r : ℝ) = Real.logb 2 r * ((r : ℝ) / 32) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hr0]
  rw [e]
  exact rpow_le_cost hr

theorem coefficientCostConstant_le_sharp {q : ℕ} (hq : 2 ≤ q) :
    (Real.log 8 + 2 * Real.log 16 + 2 + (Real.sqrt q + 1) ^ 2 + 4) / Real.log 2 +
        16 * ((Real.sqrt q + 1) ^ 2 + 4) *
          (156000 * (1 + (1 + 8 * Real.log q) / Real.log 2)) + 4 ≤
      129000000 * q * Real.logb 2 q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  have hL : 1 ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hq'
  have hlq : Real.log q = Real.logb 2 q * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hl2'.ne']
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hx2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have h2x : 2.8284 * Real.sqrt q ≤ q + 2 := by nlinarith [sq_nonneg (Real.sqrt q - 1.4142)]
  have hS : (Real.sqrt q + 1) ^ 2 + 4 ≤ 4.91423 * q := by nlinarith
  have hA : (Real.log 8 + 2 * Real.log 16 + 2 + (Real.sqrt q + 1) ^ 2 + 4) / Real.log 2 ≤
      11 + 2 * ((Real.sqrt q + 1) ^ 2 + 6) := by
    rw [div_le_iff₀ hl2', h8, h16]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt q + 1) ^ 2 + 6)
      (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)]
  have hB' : (1 + 8 * Real.log q) / Real.log 2 ≤ 9.4427 * Real.logb 2 q := by
    rw [div_le_iff₀ hl2', hlq]
    nlinarith [mul_le_mul_of_nonneg_right hL hl2'.le]
  have hB0 : 0 ≤ 1 + (1 + 8 * Real.log q) / Real.log 2 := by
    have := div_nonneg (by linarith : (0 : ℝ) ≤ 1 + 8 * Real.log q) hl2'.le
    linarith
  have hP : 16 * ((Real.sqrt q + 1) ^ 2 + 4) *
      (156000 * (1 + (1 + 8 * Real.log q) / Real.log 2)) ≤
      16 * (4.91423 * q) * (156000 * (10.4427 * Real.logb 2 q)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have hqL : (q : ℝ) ≤ q * Real.logb 2 q := le_mul_of_one_le_right (by linarith) hL
  linarith

theorem cor_coefficient_cost_sharp : ∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∃ π : Equiv.Perm (Fin n), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (M : ℕ) (c : Fin M → ℂ)
          (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          (∀ a b, ‖c a‖ = ‖c b‖) ∧
          (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n) ≤ ε ∧
          Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤
            129000000 * q * Real.logb 2 q * (1 + averageLeastChoiEntropy U *
              Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 +
                Real.logb 2 (1 / ε)) := by
  intro q hq n U hU
  obtain ⟨σ, hσ⟩ := uniformCoefficientCost q hq n U hU
  refine ⟨σ, fun ε hε0 hε1 => ?_⟩
  obtain ⟨M, c, V, heq, hV, herr, hcost⟩ := hσ ε hε0 hε1
  refine ⟨M, c, V, heq, hV, herr, hcost.trans (mul_le_mul_of_nonneg_right
    (coefficientCostConstant_le_sharp hq) ?_)⟩
  have hE0 := averageLeastChoiEntropy_nonneg (by omega : 0 < q) hU
  have hΛ0 : 0 ≤ averageLeastChoiEntropy U *
      Real.logb 2 (2 + n / averageLeastChoiEntropy U) := by
    have : 0 ≤ (n : ℝ) / averageLeastChoiEntropy U := div_nonneg (Nat.cast_nonneg n) hE0
    exact mul_nonneg hE0 (Real.logb_nonneg one_lt_two (by linarith))
  have hℓ0 : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hε0]; linarith)
  have : 0 ≤ averageLeastChoiEntropy U *
      Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 := div_nonneg hΛ0 (by positivity)
  linarith

theorem one_add_logb_le_inv_sq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    1 + Real.logb 2 (1 / ε) ≤ 1 / ε ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ε := ⟨_, rfl⟩
  have ht1 : 1 < t := by rw [ht, lt_div_iff₀ h0]; linarith
  have hsq : 1 / ε ^ 2 = t ^ 2 := by rw [ht, div_pow, one_pow]
  rw [hsq, ← ht]
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hb : Real.logb 2 t ≤ 1.4427 * (t - 1) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hl2.le (by linarith : (0 : ℝ) ≤ t - 1)]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < t - 1) (by linarith : (0 : ℝ) < t - 0.4427)]

theorem cor_fixed_accuracy_cost_sharp : ∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∃ π : Equiv.Perm (Fin n), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (M : ℕ) (c : Fin M → ℂ)
          (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          (∀ a b, ‖c a‖ = ‖c b‖) ∧
          (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n) ≤ ε ∧
          Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤
            129000000 * q * Real.logb 2 q / ε ^ 2 *
              (1 + averageLeastChoiEntropy U *
                Real.logb 2 (2 + n / averageLeastChoiEntropy U)) := by
  intro q hq n U hU
  obtain ⟨π, hπ⟩ := cor_coefficient_cost_sharp q hq n U hU
  refine ⟨π, fun ε h0 h1 => ?_⟩
  obtain ⟨M, c, V, h1', h2', h3', h4'⟩ := hπ ε h0 h1
  refine ⟨M, c, V, h1', h2', h3', h4'.trans ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hK : 0 ≤ (129000000 : ℝ) * q * Real.logb 2 q :=
    mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two hq1)
  have hb := one_add_logb_le_inv_sq h0 h1
  set Λ := averageLeastChoiEntropy U * Real.logb 2 (2 + n / averageLeastChoiEntropy U)
  have e1 : (129000000 : ℝ) * q * Real.logb 2 q / ε ^ 2 * (1 + Λ) =
      129000000 * q * Real.logb 2 q * ((1 + Λ) * (1 / ε ^ 2)) := by ring
  have e2 : Λ / ε ^ 2 = Λ * (1 / ε ^ 2) := by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hK
  linarith

theorem mul_logb_two_add_div_mono {E E₀ x : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hEE : E ≤ E₀) :
    E * Real.logb 2 (2 + x / E) ≤ E₀ * Real.logb 2 (2 + x / E₀) := by
  have hE₀ : 0 ≤ E₀ := hE.trans hEE
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hE.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    have : 0 ≤ x / E₀ := div_nonneg hx hE₀
    exact mul_nonneg hE₀ (Real.logb_nonneg one_lt_two (by linarith))
  have hE₀' : 0 < E₀ := h0.trans_le hEE
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x / E₀ := ⟨_, rfl⟩
  obtain ⟨z, hz'⟩ : ∃ z : ℝ, z = x / E := ⟨_, rfl⟩
  rw [← hy, ← hz']
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg hx hE₀
  have hz0 : 0 ≤ z := by rw [hz']; exact div_nonneg hx hE
  have hb : 0 < 2 + y := by linarith
  have ha : 0 < 2 + z := by linarith
  have hz : E * z = x := by rw [hz', ← mul_div_assoc, mul_div_cancel_left₀ x h0.ne']
  have hyy : E₀ * y = x := by rw [hy, ← mul_div_assoc, mul_div_cancel_left₀ x hE₀'.ne']
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (2 + z) / (2 + y) := ⟨_, rfl⟩
  have hu : u * (2 + y) = 2 + z := by rw [hu', div_mul_cancel₀ _ hb.ne']
  have h1 : Real.log (2 + z) - Real.log (2 + y) ≤ u - 1 := by
    rw [hu', ← Real.log_div ha.ne' hb.ne']
    exact Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h2 : 1 + y ≤ (2 + y) * Real.log (2 + y) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at h
    have hbinv : (2 + y) * (2 + y)⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hb.le]
  have hA : E * (u * (2 + y)) = E * (2 + z) := by rw [hu]
  have hD := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ E₀ - E)
  have h7 : E * (u - 1) * (2 + y) ≤ (E₀ - E) * Real.log (2 + y) * (2 + y) := by
    nlinarith
  have h8 := le_of_mul_le_mul_right h7 hb
  have h6 := mul_le_mul_of_nonneg_left h1 hE
  have key : E * Real.log (2 + z) ≤ E₀ * Real.log (2 + y) := by nlinarith
  have e1 : E * (Real.log (2 + z) / Real.log 2) = E * Real.log (2 + z) / Real.log 2 :=
    (mul_div_assoc _ _ _).symm
  have e2 : E₀ * (Real.log (2 + y) / Real.log 2) = E₀ * Real.log (2 + y) / Real.log 2 :=
    (mul_div_assoc _ _ _).symm
  simp only [Real.logb]
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key hl2.le

theorem pow_five_le_four_pow : ∀ r : ℕ, 8 ≤ r → r ^ 5 ≤ 4 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h8 : 8 * (k + 1) ≤ 9 * k := by omega
    have h1 : (8 * (k + 1)) ^ 5 ≤ (9 * k) ^ 5 := Nat.pow_le_pow_left h8 5
    have e1 : (8 * (k + 1)) ^ 5 = 32768 * (k + 1) ^ 5 := by ring
    have e2 : (9 * k) ^ 5 = 59049 * k ^ 5 := by ring
    rw [e1, e2] at h1
    have h3 : 59049 * k ^ 5 ≤ 32768 * (4 * k ^ 5) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by norm_num)
    have h4 : (k + 1) ^ 5 ≤ 4 * k ^ 5 := Nat.le_of_mul_le_mul_left (h1.trans h3) (by norm_num)
    calc (k + 1) ^ 5 ≤ 4 * k ^ 5 := h4
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1) := by ring

theorem le_mul_logb_of_pow_le {r : ℝ} (a b : ℕ) (h : (2 : ℝ) ^ a ≤ r ^ b) :
    (a : ℝ) ≤ b * Real.logb 2 r := by
  have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) h
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1

theorem family_bound_small {r L lo N : ℝ} (k : ℕ) (hk1 : 1 ≤ k) (hlo0 : 0 ≤ lo)
    (hlo : lo ≤ L) (hN0 : 0 ≤ N) (hN : N ≤ ((2 : ℝ) ^ k - 2) * (6 * r + 20 * lo + 12))
    (hk : 180 * (k : ℝ) ≤ 1655 * r)
    (hfin : 9 * k * (6 * r + 12) + 3 ≤ (1655 * r - 180 * k) * lo) :
    9 * ((6 * r + 20 * L + 12) * Real.logb 2 (2 + N / (6 * r + 20 * L + 12))) + 3 ≤
      1655 * r * L := by
  have hE : 0 < 6 * r + 20 * L + 12 := by linarith
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
  have hN' : N ≤ ((2 : ℝ) ^ k - 2) * (6 * r + 20 * L + 12) :=
    hN.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hd0 : 0 ≤ N / (6 * r + 20 * L + 12) := div_nonneg hN0 hE.le
  have hb : 2 + N / (6 * r + 20 * L + 12) ≤ 2 ^ k := by
    have : N / (6 * r + 20 * L + 12) ≤ 2 ^ k - 2 := by
      rw [div_le_iff₀ hE]
      exact hN'
    linarith
  have hlog : Real.logb 2 (2 + N / (6 * r + 20 * L + 12)) ≤ k := by
    have h := Real.logb_le_logb_of_le one_lt_two (by linarith) hb
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  have h1 := mul_le_mul_of_nonneg_left hlog hE.le
  have h2 := mul_le_mul_of_nonneg_left hlo (by linarith : (0 : ℝ) ≤ 1655 * r - 180 * k)
  linarith

theorem family_bound_large {r : ℕ} (hr : 8 ≤ r) :
    9 * ((6 * (r : ℝ) + 20 * Real.logb 2 r + 12) *
      Real.logb 2 (2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) /
        (6 * (r : ℝ) + 20 * Real.logb 2 r + 12))) + 3 ≤ 1655 * r * Real.logb 2 r := by
  have hr' : (8 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hL0 : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg one_lt_two (by linarith)
  have h5 : 5 * Real.logb 2 (r : ℝ) ≤ 2 * r := by
    have h' : (r : ℝ) ^ 5 ≤ (2 : ℝ) ^ (2 * r) := by
      rw [pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num]
      exact_mod_cast pow_five_le_four_pow r hr
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) h'
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h1
    push_cast at h1
    linarith
  have hE0 : 0 < 6 * (r : ℝ) + 20 * Real.logb 2 r + 12 := by linarith
  have hn : ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) = (r : ℝ) ^ 12 + (r : ℝ) ^ 10 := by
    push_cast
    ring
  have hdiv : ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) / (6 * (r : ℝ) + 20 * Real.logb 2 r + 12) ≤
      ((r : ℝ) ^ 11 + (r : ℝ) ^ 9) / 6 := by
    rw [div_le_div_iff₀ hE0 (by norm_num), hn]
    have h0 : 0 ≤ (r : ℝ) ^ 11 + (r : ℝ) ^ 9 := by positivity
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 20 * Real.logb 2 r + 12)]
  have h9 : (512 : ℝ) ≤ (r : ℝ) ^ 9 := by
    calc (512 : ℝ) = 2 ^ 9 := by norm_num
      _ ≤ (r : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
  have h64 : (64 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have h11 : 64 * (r : ℝ) ^ 9 ≤ (r : ℝ) ^ 11 := by
    rw [show (r : ℝ) ^ 11 = (r : ℝ) ^ 2 * (r : ℝ) ^ 9 by ring]
    exact mul_le_mul_of_nonneg_right h64 (by positivity)
  have hd0 : 0 ≤ ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) / (6 * (r : ℝ) + 20 * Real.logb 2 r + 12) :=
    div_nonneg (Nat.cast_nonneg _) hE0.le
  have hb : 2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) / (6 * (r : ℝ) + 20 * Real.logb 2 r + 12) ≤
      (r : ℝ) ^ 11 / 4 := by linarith
  have hlogb : Real.logb 2 (2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) /
      (6 * (r : ℝ) + 20 * Real.logb 2 r + 12)) ≤ 11 * Real.logb 2 r - 2 := by
    have h := Real.logb_le_logb_of_le one_lt_two (by linarith) hb
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      norm_num
    rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow, h4, Nat.cast_ofNat] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left hlogb hE0.le
  have hA := mul_le_mul_of_nonneg_left h5 hL0
  have hB := mul_le_mul_of_nonneg_right hr' hL0
  have hrL : 0 ≤ (r : ℝ) * Real.logb 2 r := mul_nonneg hr0.le hL0
  linarith

theorem logb_two_ge {r : ℕ} {lo : ℝ} (a b : ℕ) (hb : 0 < b) (h : 2 ^ a ≤ r ^ b)
    (hlo : lo * b ≤ a) : lo ≤ Real.logb 2 r := by
  have h' : (2 : ℝ) ^ a ≤ (r : ℝ) ^ b := by exact_mod_cast h
  have h2 := le_mul_logb_of_pow_le a b h'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_lt_mul_of_pos_right hc hb']

theorem family_bound (r : ℕ) (hr : 2 ≤ r) :
    9 * ((6 * (r : ℝ) + 20 * Real.logb 2 r + 12) *
      Real.logb 2 (2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) /
        (6 * (r : ℝ) + 20 * Real.logb 2 r + 12))) + 3 ≤ 1655 * r * Real.logb 2 r := by
  rcases le_or_gt 8 r with h8 | h8
  · exact family_bound_large h8
  · have h : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact family_bound_small (lo := 1) 7 (by norm_num) (by norm_num)
        (logb_two_ge 1 1 (by norm_num) (by norm_num) (by norm_num))
        (by positivity) (by norm_num) (by norm_num) (by norm_num)
    · exact family_bound_small (lo := 31 / 20) 14 (by norm_num) (by norm_num)
        (logb_two_ge 31 20 (by norm_num) (by norm_num) (by norm_num))
        (by positivity) (by norm_num) (by norm_num) (by norm_num)
    · exact family_bound_small (lo := 2) 18 (by norm_num) (by norm_num)
        (logb_two_ge 2 1 (by norm_num) (by norm_num) (by norm_num))
        (by positivity) (by norm_num) (by norm_num) (by norm_num)
    · exact family_bound_small (lo := 2) 22 (by norm_num) (by norm_num)
        (logb_two_ge 2 1 (by norm_num) (by norm_num) (by norm_num))
        (by positivity) (by norm_num) (by norm_num) (by norm_num)
    · exact family_bound_small (lo := 2) 25 (by norm_num) (by norm_num)
        (logb_two_ge 2 1 (by norm_num) (by norm_num) (by norm_num))
        (by positivity) (by norm_num) (by norm_num) (by norm_num)
    · exact family_bound_small (lo := 5 / 2) 28 (by norm_num) (by norm_num)
        (logb_two_ge 5 2 (by norm_num) (by norm_num) (by norm_num))
        (by positivity) (by norm_num) (by norm_num) (by norm_num)

theorem cor_cost_family_upper_sharp (r : ℕ) (hr : 2 ≤ r) :
    ∀ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ →
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) →
      ∃ (π : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧
        (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 427000000000 * r * Real.logb 2 r := by
  have hA := cor_coefficient_cost_sharp 2 le_rfl
  set K : ℝ := 129000000 * ((2 : ℕ) : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ) with hKdef
  have hK2 : K = 258000000 := by
    rw [hKdef, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    ring
  intro U hU hent
  obtain ⟨σ, hσ⟩ := hA _ U hU
  obtain ⟨M, c, V, heq, hV, herr, hcost⟩ := hσ (1 / 3) (by norm_num) (by norm_num)
  refine ⟨σ, M, c, V, heq, hV, by simpa only [Nat.cast_ofNat] using herr, hcost.trans ?_⟩
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hL0 : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg one_lt_two (by linarith)
  have hrL : 0 ≤ (r : ℝ) * Real.logb 2 r := mul_nonneg (by linarith) hL0
  have hE0 := averageLeastChoiEntropy_nonneg (by norm_num : 0 < 2) hU
  have hmono := mul_logb_two_add_div_mono (Nat.cast_nonneg (α := ℝ) (r ^ 10 * (r ^ 2 + 1)))
    hE0 (averageLeastChoiEntropy_le hent)
  have hkey := family_bound r hr
  have h3 : Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
    have e : (1 : ℝ) / (1 / 3) = 3 := by norm_num
    rw [e]
    calc Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
      _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have e9 : ∀ x : ℝ, x / (1 / 3) ^ 2 = 9 * x := fun x => by ring
  rw [e9, hK2]
  linarith

theorem cor_cost_family_entropy_sharp (r : ℕ) (hr : 2 ^ 40 ≤ r) :
    ∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) ∧
      (∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          1 / 32 * r * Real.logb 2 r ≤ Real.logb 2 (∑ j, ‖c j‖) ∧
          1 / 32 * r * Real.logb 2 r ≤ Real.logb 2 (1 + m + ∑ j, ‖c j‖)) ∧
      (r : ℝ) / 2 ^ 40 ≤ averageLeastChoiEntropy U ∧ averageLeastChoiEntropy U ≤ 32 * r := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  obtain ⟨U, hU, hent, hlow, -⟩ :=
    cor_cost_family_sharp (fun _ h => cor_cost_asymptotic_explicit h) r hr
  obtain ⟨hE0, hE32, -⟩ := averageLeastChoiEntropy_mul_logb_le hr2 hU hent
  refine ⟨U, hU, hent, hlow, ?_, hE32⟩
  have hA := cor_coefficient_cost_sharp 2 le_rfl
  set K : ℝ := 129000000 * ((2 : ℕ) : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ) with hKdef
  have hK2 : K = 258000000 := by
    rw [hKdef, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    ring
  obtain ⟨σ, hσ⟩ := hA _ U hU
  obtain ⟨M, c, V, -, hV, herr, hcost⟩ := hσ (1 / 3) (by norm_num) (by norm_num)
  have hcomb : ∑ j, c j • (permutationOperator σ * productOperator (V j)) =
      permutationOperator σ * ∑ a, c a • productOperator (V a) := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Matrix.mul_smul _ _ _).symm
  have hl := (hlow M (fun _ => σ) c V hV
    (by simpa only [hcomb, Nat.cast_ofNat] using herr)).2
  have hr' : (2 : ℝ) ^ 40 ≤ r := by exact_mod_cast hr
  have hl40 : (40 : ℝ) ≤ Real.logb 2 r := by
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hr'
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h
    norm_num at h
    exact h
  have h14 := logb_two_add_le hr2
  have h34 := mul_logb_two_add_div_le (r ^ 10 * (r ^ 2 + 1)) hE0
    (le_refl (averageLeastChoiEntropy U))
  set e := averageLeastChoiEntropy U
  set l := Real.logb 2 r
  have hΛ : e * Real.logb 2 (2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) / e) ≤ 14 * e * l + 2 := by
    refine h34.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h14 hE0]
  have h3 : Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
    have e3 : (1 : ℝ) / (1 / 3) = 3 := by norm_num
    rw [e3]
    calc Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
      _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have e9 : ∀ x : ℝ, x / (1 / 3) ^ 2 = 9 * x := fun x => by ring
  have hup : 1 / 32 * r * l ≤ 258000000 * (21 + 126 * e * l) := by
    refine hl.trans (hcost.trans ?_)
    rw [hK2, e9]
    nlinarith
  have hrl : (2 : ℝ) ^ 40 * 40 ≤ r * l := mul_le_mul hr' hl40 (by norm_num) (by positivity)
  have hmul : (r : ℝ) * l ≤ (2 ^ 40 * e) * l := by
    norm_num at hrl ⊢
    linarith
  have hlpos : 0 < l := by linarith
  have hre := le_of_mul_le_mul_right hmul hlpos
  rw [div_le_iff₀ (by positivity)]
  norm_num at hre ⊢
  linarith

theorem cor_cost_family_window (r : ℕ) (hr : 2 ^ 40 ≤ r) :
    ∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) ∧
      (∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          1 / 32 * r * Real.logb 2 r ≤ Real.logb 2 (∑ j, ‖c j‖) ∧
          1 / 32 * r * Real.logb 2 r ≤ Real.logb 2 (1 + m + ∑ j, ‖c j‖)) ∧
      (r : ℝ) / 2 ^ 42 ≤ averageLeastChoiEntropy U ∧ averageLeastChoiEntropy U ≤ 32 * r ∧
      ∃ (π : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧
        (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r := by
  obtain ⟨U, hU, hent, hlow, hlo, hhi⟩ :=
    cor_cost_family_entropy (fun _ h => cor_cost_asymptotic_explicit h) r hr
  exact ⟨U, hU, hent, hlow, hlo, hhi,
    cor_cost_family_upper r (le_trans (by norm_num) hr) U hU hent⟩

theorem exists_productOperator_expansion_orthonormal {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ) :
    ∃ (σ : Equiv.Perm (Fin n)) (U' : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (H : ℝ)
      (W : (Fin n → Fin (q * q)) → Fin n → Matrix (Fin q) (Fin q) ℂ),
      U' ∈ unitaryGroup (Fin n → Fin q) ℂ ∧ permutationOperator σ * U' = U ∧
      0 ≤ H ∧
      H ≤ n * truncatedQaryEntropy (q * q) (500 * (312 * averageLeastChoiEntropy U) / n) ∧
      (∀ x i, ∑ y, ∑ z, ‖W x i y z‖ ^ 2 = q) ∧
      (∀ x x', star (pairVector (productOperator (W x))) ⬝ᵥ pairVector (productOperator (W x')) =
        if x = x' then 1 else 0) ∧
      ∑ x, ‖(∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n‖ ^ 2 = 1 ∧
      (∀ x, ‖(∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n‖ ≤ 1) ∧
      ∀ h : ℝ, 0 < h → ∃ L : Finset (Fin n → Fin (q * q)),
        (∀ x ∈ L, Real.exp (-h) ≤
          ‖(∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n‖ ^ 2) ∧
        (L.card : ℝ) ≤ Real.exp h ∧
        frobeniusNorm (U' - ∑ x ∈ L, ((∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) /
          (q : ℂ) ^ n) • productOperator (W x)) / Real.sqrt ((q : ℝ) ^ n) ≤
            Real.sqrt (H / h) := by
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨σ, hσ⟩ := exists_perm_vonNeumannEntropy_choiVector_le hq hU
  set e := (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
    (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n with he
  have hee : averageLeastChoiEntropy U = e := rfl
  rw [hee]
  set U' := permutationOperator σ⁻¹ * U
  have hU' : U' ∈ unitaryGroup (Fin n → Fin q) ℂ :=
    Submonoid.mul_mem _ (permutationOperator_mem_unitaryGroup _) hU
  have hUU' : permutationOperator σ * U' = U :=
    permutationOperator_mul_permutationOperator_inv_mul σ U
  set ψ : (Fin n → Fin (q * q)) → ℂ := pairVector U' with hψdef
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    have h1 := star_pairVector_dotProduct U' U'
    rw [← star_choiVector_dotProduct, choiVector_norm hq0 hU'] at h1
    exact h1
  have hE : averageEntanglementEntropy (D := fun _ : Fin n => q * q) ψ ≤ 312 * e := by
    rw [hψdef, averageEntanglementEntropy_pairVector]
    have hK : ∀ K : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
        (choiVector U') (K.disjSum K)) ≤ 312 * e := fun K => by
      have h := vonNeumannEntropy_choiVector_permutationOperator_mul σ U' K K
      rw [hUU'] at h
      rw [← h]
      exact hσ K
    calc (∑ K : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
          (choiVector U') (K.disjSum K))) / 2 ^ n
        ≤ (∑ _K : Finset (Fin n), 312 * e) / 2 ^ n :=
          div_le_div_of_nonneg_right (sum_le_sum fun K _ => hK K) (by positivity)
      _ = 312 * e := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
  have hd : 2 ≤ q * q := by nlinarith
  obtain ⟨v, hv₁, hv₂⟩ := exists_productBasis hd n (fun _ => q * q)
    (fun _ => ⟨by nlinarith, le_rfl⟩) ψ hψ
  set p : (Fin n → Fin (q * q)) → ℝ :=
    fun x => ‖star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ‖ ^ 2 with hpdef
  set H := ∑ x, Real.negMulLog (p x)
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg _
  have hp1 : ∑ x, p x = 1 := by
    have e1 := sum_norm_sq_inner_eq (fun x => productVector (D := fun _ => q * q) (v x)) hv₁ ψ
    rw [hψ] at e1
    exact_mod_cast e1
  have hp1' : ∀ x, p x ≤ 1 := fun x => by
    rw [← hp1]
    exact single_le_sum (fun y _ => hp0 y) (mem_univ x)
  have hH0 : 0 ≤ H := sum_nonneg fun x _ => Real.negMulLog_nonneg (hp0 x) (hp1' x)
  have hE0 := averageEntanglementEntropy_nonneg ψ hψ
  have hHle : H ≤ n * truncatedQaryEntropy (q * q) (500 * (312 * e) / n) := by
    refine hv₂.trans (mul_le_mul_of_nonneg_left ?_ hn'.le)
    have ha : 0 ≤ 500 * averageEntanglementEntropy (D := fun _ : Fin n => q * q) ψ / n := by
      positivity
    have hab : 500 * averageEntanglementEntropy (D := fun _ : Fin n => q * q) ψ / n ≤
        500 * (312 * e) / n := by gcongr
    exact monotoneOn_truncatedQaryEntropy hd ha (ha.trans hab) hab
  set N : (Fin n → Fin (q * q)) → Fin n → ℝ := fun x i => ∑ a, ‖v x i a‖ ^ 2 with hNdef
  have hN0 : ∀ x i, 0 ≤ N x i := fun x i => sum_nonneg fun a _ => sq_nonneg _
  have hNprod : ∀ x, ∏ i, N x i = 1 := fun x => by
    have h1 : star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ productVector (v x) = 1 := by
      simpa using hv₁ x x
    rw [star_dotProduct_self_eq] at h1
    have h2 : ∑ z, ‖productVector (D := fun _ => q * q) (v x) z‖ ^ 2 = ∏ i, N x i := by
      simp only [hNdef, productVector, norm_prod, ← Finset.prod_pow]
      exact (Fintype.prod_sum (fun i a => ‖v x i a‖ ^ 2)).symm
    rw [h2] at h1
    exact_mod_cast h1
  have hNpos : ∀ x i, 0 < N x i := fun x i => (hN0 x i).lt_of_ne fun h0 => by
    have := prod_eq_zero (mem_univ i) h0.symm (f := N x)
    rw [hNprod] at this
    exact one_ne_zero this
  set W : (Fin n → Fin (q * q)) → Fin n → Matrix (Fin q) (Fin q) ℂ :=
    fun x i => ((Real.sqrt q / Real.sqrt (N x i) : ℝ) : ℂ) • pairMatrix (v x i) with hWdef
  have hW : ∀ x i, ∑ y, ∑ z, ‖W x i y z‖ ^ 2 = q := fun x i => by
    simp only [hWdef, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
      sum_norm_sq_pairMatrix, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt hq'.le, Real.sq_sqrt (hN0 x i)]
    have := (hNpos x i).ne'
    field_simp
    rfl
  have hu : ∀ x, productVector (D := fun _ => q * q) (v x) = pairVector (productOperator (W x)) :=
    fun x => by
      rw [productVector_eq_pairVector hq0 (v x)]
      have hs1 : ∏ i, Real.sqrt (N x i) = 1 := by
        have h2 : (∏ i, Real.sqrt (N x i)) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          simp only [Real.sq_sqrt (hN0 x _)]
          exact hNprod x
        have h0 : 0 ≤ ∏ i, Real.sqrt (N x i) := prod_nonneg fun i _ => Real.sqrt_nonneg _
        nlinarith
      have hP : productOperator (W x) = ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) •
          productOperator (fun i => pairMatrix (v x i)) := by
        simp only [hWdef]
        rw [productOperator_smul]
        congr 1
        rw [← Complex.ofReal_prod, prod_div_distrib, hs1, div_one, prod_const, card_univ,
          Fintype.card_fin, sqrt_pow_eq _ hq'.le]
      rw [hP, pairVector_smul]
  set c : (Fin n → Fin (q * q)) → ℂ :=
    fun x => star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ with hcdef
  have hcP : ∀ x, c x = (∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n :=
    fun x => by
      simp only [hcdef]
      rw [hu x, hψdef, star_pairVector_dotProduct]
  have hc1 : ∀ x, ‖c x‖ ≤ 1 := fun x => by
    have h1 : ‖c x‖ ^ 2 ≤ 1 := hp1' x
    nlinarith [norm_nonneg (c x)]
  have hON : ∀ x x', star (pairVector (productOperator (W x))) ⬝ᵥ
      pairVector (productOperator (W x')) = if x = x' then 1 else 0 := fun x x' => by
    rw [← hu x, ← hu x']
    exact hv₁ x x'
  have hsum : ∑ x, ‖(∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n‖ ^ 2 =
      1 := by
    refine (sum_congr rfl fun x _ => ?_).trans hp1
    have h1 : ‖c x‖ ^ 2 = p x := rfl
    rw [← h1, hcP x]
  refine ⟨σ, U', H, W, hU', hUU', hH0, hHle, hW, hON, hsum,
    fun x => by rw [← hcP x]; exact hc1 x, fun h hh => ?_⟩
  set L := univ.filter (fun x => Real.exp (-h) ≤ p x) with hLdef
  have hLcard : (L.card : ℝ) ≤ Real.exp h := card_filter_le_exp p hp0 hp1 h
  have htail : ∑ x ∈ univ.filter (fun x => ¬ Real.exp (-h) ≤ p x), p x ≤ H / h :=
    sum_filter_le_div p hp0 hp1' hh
  refine ⟨L, fun x hx => ?_, hLcard, ?_⟩
  · rw [← hcP x]
    exact (mem_filter.mp hx).2
  · have hΦ : ∑ x ∈ L, ((∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) /
        (q : ℂ) ^ n) • productOperator (W x) = ∑ x ∈ L, c x • productOperator (W x) :=
      sum_congr rfl fun x _ => by rw [hcP x]
    rw [hΦ]
    have hvec : ψ - ∑ x ∈ L, (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) •
        productVector (D := fun _ => q * q) (v x) =
          pairVector (U' - ∑ x ∈ L, c x • productOperator (W x)) := by
      rw [pairVector_sub, pairVector_sum_smul, hψdef]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [← hu x]
    rw [← euclideanNorm_pairVector, ← hvec]
    have e1 := star_sub_sum_dotProduct (fun x => productVector (D := fun _ => q * q) (v x)) hv₁
      ψ L
    rw [star_dotProduct_self_eq, hψ] at e1
    have e2 : ∀ x, star (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) *
        (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) = ((p x : ℝ) : ℂ) := fun x => by
      rw [star_mul_self_eq]
    simp only [e2] at e1
    have e3 : ∑ w, ‖(ψ - ∑ x ∈ L, (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) •
        productVector (D := fun _ => q * q) (v x)) w‖ ^ 2 = 1 - ∑ x ∈ L, p x := by
      exact_mod_cast e1
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => Real.exp (-h) ≤ p x) p
    rw [hp1] at hs
    unfold euclideanNorm
    refine Real.sqrt_le_sqrt ?_
    rw [e3]
    simp only [hLdef] at *
    linarith

end P0019Cost
