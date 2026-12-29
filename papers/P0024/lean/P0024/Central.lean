module

public import P0024.Triangular

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061

universe u

variable {K : Type u} [Field K]

theorem sixteen_pow_le_mul_centralBinom_sq (n : ℕ) (hn : 1 ≤ n) :
    16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hpos : 0 < (n + 1) ^ 2 := by positivity
    have hq : 4 * n * (n + 1) ≤ (2 * n + 1) ^ 2 := by nlinarith
    refine le_of_mul_le_mul_right ?_ hpos
    calc 16 ^ (n + 1) * (n + 1) ^ 2 = 16 * (n + 1) * (16 ^ n * (n + 1)) := by ring
      _ ≤ 16 * (n + 1) * ((4 * n * n.centralBinom ^ 2) * (n + 1)) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul ih le_rfl)
      _ = 16 * (n + 1) * ((4 * n * (n + 1)) * n.centralBinom ^ 2) := by ring
      _ ≤ 16 * (n + 1) * ((2 * n + 1) ^ 2 * n.centralBinom ^ 2) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul hq le_rfl)
      _ = 4 * (n + 1) * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by ring
      _ = 4 * (n + 1) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by rw [h]
      _ = 4 * (n + 1) * (n + 1).centralBinom ^ 2 * (n + 1) ^ 2 := by ring

theorem four_pow_le_choose_half_sq (k : ℕ) :
    4 ^ k ≤ (2 * k + 2) * (k.choose (k / 2)) ^ 2 := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h2 : 2 * n / 2 = n := by omega
    rw [h2, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · have h := sixteen_pow_le_mul_centralBinom_sq n hn
      have h4 : (4 : ℕ) ^ 2 = 16 := by norm_num
      rw [h4]
      calc 16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := h
        _ ≤ (2 * (2 * n) + 2) * n.centralBinom ^ 2 := Nat.mul_le_mul (by omega) le_rfl
  · have h2 : (2 * n + 1) / 2 = n := by omega
    rw [h2]
    have hc : (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
        Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have h := sixteen_pow_le_mul_centralBinom_sq (n + 1) (by omega)
    rw [hc] at h
    refine le_of_mul_le_mul_right ?_ (by norm_num : 0 < 4)
    calc 4 ^ (2 * n + 1) * 4 = 16 ^ (n + 1) := by
          rw [pow_succ, pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
          ring
      _ ≤ 4 * (n + 1) * (2 * (2 * n + 1).choose n) ^ 2 := h
      _ = (2 * (2 * n + 1) + 2) * (2 * n + 1).choose n ^ 2 * 4 := by ring

theorem two_pow_div_sqrt_le_choose (k : ℕ) :
    (2 : ℝ) ^ k / Real.sqrt (2 * k + 2) ≤ (k.choose (k / 2) : ℝ) := by
  have hs : 0 < Real.sqrt (2 * k + 2) := Real.sqrt_pos.mpr (by positivity)
  have h4 : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 2) * (k.choose (k / 2) : ℝ) ^ 2 := by
    exact_mod_cast four_pow_le_choose_half_sq k
  have e : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [div_le_iff₀ hs]
  calc (2 : ℝ) ^ k = Real.sqrt (((2 : ℝ) ^ k) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((2 * (k : ℝ) + 2) * (k.choose (k / 2) : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [e]; exact h4)
    _ = (k.choose (k / 2) : ℝ) * Real.sqrt (2 * k + 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _), mul_comm]

theorem cor_triangular_rate (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * (1 - a) / Real.sqrt (2 * k + 2) ≤
      a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k := by
  have hm := cor_middle_layer (K := K) k ha0 ha1
  have hc := two_pow_div_sqrt_le_choose k
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hq : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have h1 : a * (1 - a) * (2 ^ k / Real.sqrt (2 * k + 2)) ≤
      a * (1 - a) * (k.choose (k / 2) : ℝ) := mul_le_mul_of_nonneg_left hc hq
  have h2 : a * (1 - a) / Real.sqrt (2 * k + 2) * 2 ^ k ≤
      a * 2 ^ k - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) := by
    have e : a * (1 - a) / Real.sqrt (2 * k + 2) * 2 ^ k =
        a * (1 - a) * (2 ^ k / Real.sqrt (2 * k + 2)) := by ring
    linarith
  have h3 : a - bernoulliAvg a a
      (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k =
      (a * 2 ^ k - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ))) / 2 ^ k := by
    rw [sub_div, mul_div_cancel_right₀ _ hp.ne']
  rw [h3, le_div_iff₀ hp]
  exact h2

theorem cor_triangular_rate_sqrt (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * (1 - a) / (2 * Real.sqrt k) ≤
      a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k := by
  refine le_trans ?_ (cor_triangular_rate k ha0 ha1)
  have hq : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have hs : 0 < Real.sqrt (2 * k + 2) := Real.sqrt_pos.mpr (by positivity)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : Real.sqrt (2 * k + 2) ≤ 2 * Real.sqrt k := by
    have e : 2 * Real.sqrt k = Real.sqrt (4 * k) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt (by linarith)
  exact div_le_div_of_nonneg_left hq hs hle

theorem cor_triangular_sqrt_ge (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * (1 - a) / 2 ≤
      Real.sqrt k * (a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k) := by
  have h := cor_triangular_rate_sqrt (K := K) k hk ha0 ha1
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

theorem cor_triangular_not_tendsto {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ Tendsto (fun k : ℕ => Real.sqrt k * (a - bernoulliAvg a a
      (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k)) atTop (𝓝 0) := by
  intro h
  have hpos : 0 < a * (1 - a) / 2 := by
    have : 0 < 1 - a := by linarith
    positivity
  obtain ⟨k, hk1, hk2⟩ :=
    (((tendsto_order.mp h).2 _ hpos).and (eventually_ge_atTop 1)).exists
  have := cor_triangular_sqrt_ge (K := K) k hk2 ha0.le ha1.le
  linarith

theorem cor_triangular_not_little_o {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ε : ℕ → ℝ)
    (hε : ∀ k : ℕ, |bernoulliAvg a a
      (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k - min a a| ≤ ε k) :
    ¬ Tendsto (fun k : ℕ => Real.sqrt k * ε k) atTop (𝓝 0) := by
  intro h
  have hpos : 0 < a * (1 - a) / 2 := by
    have : 0 < 1 - a := by linarith
    positivity
  obtain ⟨k, hk1, hk2⟩ :=
    (((tendsto_order.mp h).2 _ hpos).and (eventually_ge_atTop 1)).exists
  have h1 := cor_triangular_sqrt_ge (K := K) k hk2 ha0.le ha1.le
  have h2 := hε k
  rw [min_self, abs_sub_comm] at h2
  have h3 := (le_abs_self _).trans h2
  have hs : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 hs
  linarith

end P0024
