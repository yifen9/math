module

public import P0019.Theorems
public import P0019.Factorial

@[expose] public section

namespace P0019

open B0077
open scoped Matrix.Norms.Frobenius

theorem two_pow_mul_pow_le_factorial {r : ℕ} (hr : 2 ^ 18 ≤ r) :
    2 ^ (16 * r + 16) * r ^ 80 ≤ r.factorial := by
  have hr' : 3640 ≤ r := le_trans (by norm_num) hr
  have h1 := pow_self_le_three_pow_mul_factorial r
  have h38 : 3 ^ (5 * r) ≤ 2 ^ (8 * r) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) r
  have hr400 : 400 ≤ 5 * r := by omega
  have key : (2 ^ (16 * r + 16) * r ^ 80 * 3 ^ r) ^ 5 ≤ (r ^ r) ^ 5 := by
    calc (2 ^ (16 * r + 16) * r ^ 80 * 3 ^ r) ^ 5
        = 2 ^ (80 * r + 80) * 3 ^ (5 * r) * r ^ 400 := by ring
      _ ≤ 2 ^ (80 * r + 80) * 2 ^ (8 * r) * r ^ 400 :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl h38) le_rfl
      _ = 2 ^ (88 * r + 80) * r ^ 400 := by ring
      _ ≤ 2 ^ (18 * (5 * r - 400)) * r ^ 400 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl
      _ = (2 ^ 18) ^ (5 * r - 400) * r ^ 400 := by rw [pow_mul]
      _ ≤ r ^ (5 * r - 400) * r ^ 400 := Nat.mul_le_mul (Nat.pow_le_pow_left hr _) le_rfl
      _ = (r ^ r) ^ 5 := by
          rw [← pow_add, Nat.sub_add_cancel hr400, ← pow_mul, Nat.mul_comm 5 r]
  have h5 : 2 ^ (16 * r + 16) * r ^ 80 * 3 ^ r ≤ r ^ r :=
    (Nat.pow_le_pow_iff_left (by norm_num)).mp key
  have h6 : 2 ^ (16 * r + 16) * r ^ 80 * 3 ^ r ≤ r.factorial * 3 ^ r := by
    rw [Nat.mul_comm r.factorial]
    exact h5.trans h1
  exact Nat.le_of_mul_le_mul_right h6 (pow_pos (by norm_num) r)

theorem cor_cost_ge_one {r : ℕ} (hr : 2 ^ 18 ≤ r) :
    1 ≤ (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) := by
  have h := two_pow_mul_pow_le_factorial hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hpos : (0 : ℝ) < 2 ^ (r + 1) * (r : ℝ) ^ 5 := mul_pos (by positivity) (pow_pos hr0 5)
  rw [one_le_div hpos]
  have h2 : (2 ^ (r + 1) * (r : ℝ) ^ 5) ^ (16 : ℕ) ≤ (r.factorial : ℝ) := by
    have h3 : ((2 ^ (16 * r + 16) * r ^ 80 : ℕ) : ℝ) ≤ r.factorial := by exact_mod_cast h
    calc (2 ^ (r + 1) * (r : ℝ) ^ 5) ^ (16 : ℕ) = ((2 ^ (16 * r + 16) * r ^ 80 : ℕ) : ℝ) := by
          push_cast
          ring
      _ ≤ _ := h3
  have e16 : (1 / 16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ := by norm_num
  calc 2 ^ (r + 1) * (r : ℝ) ^ 5 = ((2 ^ (r + 1) * (r : ℝ) ^ 5) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
        rw [e16, Real.pow_rpow_inv_natCast hpos.le (by norm_num)]
    _ ≤ (r.factorial : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

theorem cor_cost_lt {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 2 ^ 16) :
    (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) < 2 / 3 := by
  have hf : r.factorial ≤ (2 ^ r) ^ 16 := by
    calc r.factorial ≤ r ^ r := Nat.factorial_le_pow r
      _ ≤ (2 ^ 16) ^ r := Nat.pow_le_pow_left hr' r
      _ = (2 ^ r) ^ 16 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hf' : (r.factorial : ℝ) ≤ ((2 : ℝ) ^ r) ^ (16 : ℕ) := by exact_mod_cast hf
  have e16 : (1 / 16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ := by norm_num
  have h16 : (r.factorial : ℝ) ^ (1 / 16 : ℝ) ≤ 2 ^ r := by
    calc (r.factorial : ℝ) ^ (1 / 16 : ℝ) ≤ (((2 : ℝ) ^ r) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hf' (by norm_num)
      _ = 2 ^ r := by rw [e16, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 2 ^ (r + 1) * (r : ℝ) ^ 5 :=
    mul_pos (by positivity) (pow_pos (by linarith) 5)
  rw [div_lt_iff₀ hpos]
  have h32 : (32 : ℝ) ≤ (r : ℝ) ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ (r : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hr0 5
  have e : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  rw [e]
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  nlinarith

theorem cor_cost_two :
    ((Nat.factorial 2 : ℕ) : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (2 + 1) * ((2 : ℕ) : ℝ) ^ 5) =
        2 ^ (1 / 16 : ℝ) / 256 ∧
      ((Nat.factorial 2 : ℕ) : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (2 + 1) * ((2 : ℕ) : ℝ) ^ 5) < 2 / 3 :=
  ⟨by norm_num [Nat.factorial], cor_cost_lt le_rfl (by norm_num)⟩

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

theorem cor_cost_asymptotic : ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    (2 : ℝ) ^ (c * r * Real.logb 2 r) ≤
      (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) :=
  ⟨1 / 32, by norm_num, 2 ^ 40, fun _ hr => cor_cost_asymptotic_explicit hr⟩

theorem cor_cost_superpolynomial (k : ℕ) : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) ^ k ≤
      (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) := by
  refine ⟨2 ^ 40 + 416 * k, fun r hr => ?_⟩
  have hr40 : 2 ^ 40 ≤ r := le_trans (Nat.le_add_right _ _) hr
  have hk : 416 * k ≤ r := le_trans (Nat.le_add_left _ _) hr
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (le_trans (by norm_num) hr40 : 2 ≤ r)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  refine le_trans ?_ (rpow_le_cost hr40)
  have h3 : (r : ℝ) ^ 2 + 1 ≤ (r : ℝ) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hr2 (sq_nonneg (r : ℝ)), sq_nonneg ((r : ℝ) - 1)]
  have hn : ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 13 := by
    push_cast
    calc (r : ℝ) ^ 10 * ((r : ℝ) ^ 2 + 1) ≤ (r : ℝ) ^ 10 * (r : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (r : ℝ) ^ 13 := by ring
  have hk' : (416 : ℝ) * k ≤ r := by exact_mod_cast hk
  calc ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) ^ k ≤ ((r : ℝ) ^ 13) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hn k
    _ = (r : ℝ) ^ ((13 * k : ℕ) : ℝ) := by rw [Real.rpow_natCast, ← pow_mul]
    _ ≤ (r : ℝ) ^ ((r : ℝ) / 32) := by
        refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
        rw [le_div_iff₀ (by norm_num)]
        push_cast
        linarith

theorem cor_trivial_cost {n q m : ℕ} (hq : 0 < q) {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) (π : Fin m → Equiv.Perm (Fin n))
    (c : Fin m → ℂ) (V : Fin m → Fin n → Matrix (Fin q) (Fin q) ℂ)
    (hV : ∀ j i, V j i ∈ Matrix.unitaryGroup (Fin q) ℂ) {ε : ℝ}
    (h : frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
      Real.sqrt (q ^ n) ≤ ε) :
    1 - ε ≤ ∑ j, ‖c j‖ := by
  have hcard : ((Fintype.card (Fin n → Fin q) : ℕ) : ℝ) = (q : ℝ) ^ n := by
    rw [Fintype.card_pi]
    simp
  have hN : (0 : ℝ) < Real.sqrt (q ^ n) :=
    Real.sqrt_pos.mpr (pow_pos (by exact_mod_cast hq) n)
  have hnorm : ∀ W : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ,
      W ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ → frobeniusNorm W = Real.sqrt (q ^ n) := by
    intro W hW
    rw [← hcard, ← frobeniusNorm_sq_of_mem_unitaryGroup hW,
      Real.sqrt_sq (frobeniusNorm_nonneg W)]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ,
      Φ = ∑ j, c j • (permutationOperator (π j) * productOperator (V j)) := ⟨_, rfl⟩
  rw [← hΦ] at h
  have hsum : frobeniusNorm Φ ≤ (∑ j, ‖c j‖) * Real.sqrt (q ^ n) := by
    rw [hΦ, frobeniusNorm_eq_norm, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, ← frobeniusNorm_eq_norm, hnorm _ (Submonoid.mul_mem _
      (permutationOperator_mem_unitaryGroup _) (productOperator_mem_unitaryGroup (hV j)))]
  have ht := frobeniusNorm_sub_le U Φ 0
  rw [sub_zero, sub_zero, hnorm U hU] at ht
  rw [div_le_iff₀ hN] at h
  have h1 : (1 - ε) * Real.sqrt (q ^ n) ≤ (∑ j, ‖c j‖) * Real.sqrt (q ^ n) := by linarith
  exact le_of_mul_le_mul_right h1 hN

theorem cor_cost_choi_entropy (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∑ I : Finset (Fin (r ^ 10 * (r ^ 2 + 1))), ⨅ J : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (I.disjSum J))) /
          2 ^ (r ^ 10 * (r ^ 2 + 1)) ≤ 6 * r + 20 * Real.logb 2 r + 12 ∧
      ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) ≤ ∑ j, ‖c j‖ := by
  obtain ⟨U, hU, hA, hcost⟩ := thm_coefficient_cost r hr
  refine ⟨U, hU, ?_, hcost⟩
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ I : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (I.disjSum I)) :=
        Finset.sum_le_sum fun I _ => ciInf_le (Set.finite_range _).bddBelow I
    _ ≤ ∑ _I : Finset (Fin (r ^ 10 * (r ^ 2 + 1))), (6 * r + 20 * Real.logb 2 r + 12 : ℝ) :=
        Finset.sum_le_sum fun I _ => hA I
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

theorem sum_moments_bound_blocks {x : ℝ} (hx : 2 ≤ x) :
    2 * (x ^ 2 + 1) * (((x + 1) ^ 12 + 1) / (8 * x ^ 7) ^ 2 +
      3 * ((x + 1) ^ 2) ^ 2 / (8 * x ^ 7)) ≤ 10 := by
  have hx0 : 0 < x := by linarith
  have h1 : x + 1 ≤ 3 / 2 * x := by linarith
  have h12 : (x + 1) ^ 12 ≤ (3 / 2 * x) ^ 12 := pow_le_pow_left₀ (by linarith) h1 12
  have h4 : (x + 1) ^ 4 ≤ (3 / 2 * x) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
  have hx12 : (4096 : ℝ) ≤ x ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 12
    norm_num at this
    linarith
  have hA : (x + 1) ^ 12 + 1 ≤ 130 * x ^ 12 := by
    have : (3 / 2 * x) ^ 12 = 531441 / 4096 * x ^ 12 := by ring
    nlinarith
  have hB : ((x + 1) ^ 2) ^ 2 ≤ 81 / 16 * x ^ 4 := by
    have : (3 / 2 * x) ^ 4 = 81 / 16 * x ^ 4 := by ring
    rw [← pow_mul]
    nlinarith
  have hC : x ^ 2 + 1 ≤ 5 / 4 * x ^ 2 := by nlinarith
  have t1 : ((x + 1) ^ 12 + 1) / (8 * x ^ 7) ^ 2 ≤ 130 / 64 / x ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 130 / 64 * (8 * x ^ 7) ^ 2 = 130 * x ^ 12 * x ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have t2 : 3 * ((x + 1) ^ 2) ^ 2 / (8 * x ^ 7) ≤ 243 / 128 / x ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 243 / 128 * (8 * x ^ 7) = 3 * (81 / 16 * x ^ 4) * x ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hs : 0 ≤ ((x + 1) ^ 12 + 1) / (8 * x ^ 7) ^ 2 + 3 * ((x + 1) ^ 2) ^ 2 / (8 * x ^ 7) := by
    positivity
  calc 2 * (x ^ 2 + 1) * (((x + 1) ^ 12 + 1) / (8 * x ^ 7) ^ 2 +
        3 * ((x + 1) ^ 2) ^ 2 / (8 * x ^ 7)) ≤
      2 * (5 / 4 * x ^ 2) * (130 / 64 / x ^ 2 + 243 / 128 / x ^ 3) := by
        gcongr
    _ = 5 / 2 * (130 / 64 + 243 / 128 / x) := by
        field_simp
        ring
    _ ≤ 5 / 2 * (130 / 64 + 243 / 128 / 2) := by
        gcongr
    _ ≤ 10 := by norm_num

theorem logb_rank_le_blocks {r : ℕ} (hr : 2 ≤ r) :
    Real.logb 2 (((1 + 8 * r ^ 7 * ((2 * r).choose r * (2 * r).choose r)) *
      (8 * r ^ 7 * (2 * r).choose r) : ℕ) : ℝ) ≤ 6 * r + 14 * Real.logb 2 r + 7 := by
  set C := (2 * r).choose r with hCdef
  have hC4 : C ≤ 2 ^ (2 * r) := by
    rw [hCdef, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    exact Nat.centralBinom_le_four_pow r
  have hC0 : 0 < C := Nat.choose_pos (by omega)
  have hK0 : 0 < 8 * r ^ 7 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 7)
  have hKC : 0 < 8 * r ^ 7 * (C * C) := Nat.mul_pos hK0 (Nat.mul_pos hC0 hC0)
  have hR : (1 + 8 * r ^ 7 * (C * C)) * (8 * r ^ 7 * C) ≤ 2 ^ (7 + 6 * r) * r ^ 14 := by
    have h1 : 1 + 8 * r ^ 7 * (C * C) ≤ 2 * (8 * r ^ 7 * (C * C)) := by
      omega
    calc (1 + 8 * r ^ 7 * (C * C)) * (8 * r ^ 7 * C) ≤
        2 * (8 * r ^ 7 * (C * C)) * (8 * r ^ 7 * C) := Nat.mul_le_mul_right _ h1
      _ = 128 * r ^ 14 * C ^ 3 := by ring
      _ ≤ 128 * r ^ 14 * (2 ^ (2 * r)) ^ 3 := by gcongr
      _ = 2 ^ (7 + 6 * r) * r ^ 14 := by ring
  have hpos : (0 : ℝ) < (((1 + 8 * r ^ 7 * (C * C)) * (8 * r ^ 7 * C) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (Nat.mul_pos hK0 hC0)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  calc Real.logb 2 (((1 + 8 * r ^ 7 * (C * C)) * (8 * r ^ 7 * C) : ℕ) : ℝ) ≤
      Real.logb 2 ((2 : ℝ) ^ (7 + 6 * r) * (r : ℝ) ^ 14) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hR)
    _ = 7 + 6 * r + 14 * Real.logb 2 r := by
        rw [Real.logb_mul (by positivity) (pow_ne_zero _ hr0.ne'), Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        push_cast
        ring
    _ = _ := by ring

theorem frobeniusNorm_determinantUnitary_sub_bound_blocks {r : ℕ} (hr : 2 ≤ r)
    (hn : 8 * r ^ 7 * (r * r) + 8 * r ^ 7 = 8 * r ^ 7 * (r ^ 2 + 1)) :
    (frobeniusNorm (determinantUnitary hn - determinantApproximant hn) /
      Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1)))) ^ 2 *
        (2 * ((8 * r ^ 7 * (r ^ 2 + 1) : ℕ) : ℝ)) ≤ 10 := by
  have hK : 0 < 8 * r ^ 7 := by positivity
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hx0 : (0 : ℝ) < r := by linarith
  set M2 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 2
  set M4 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 4
  have hM2le := sum_blockWeight_mul_amplitudeDeviation_sq_le r
  have hM4le := sum_blockWeight_mul_amplitudeDeviation_pow_four_le r
  have hM20 : 0 ≤ M2 := Finset.sum_nonneg fun X _ =>
    mul_nonneg (by unfold blockWeight; positivity) (sq_nonneg _)
  have hS := sum_approximationDefect_le (r := r) hK
  have hF := frobeniusNorm_sq_determinantUnitary_sub hn
  have h2n : (2 : ℝ) ^ (8 * r ^ 7 * (r ^ 2 + 1)) =
      2 ^ (8 * r ^ 7) * (2 ^ (r * r)) ^ (8 * r ^ 7) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hQ : (0 : ℝ) < 2 ^ (8 * r ^ 7) * (2 ^ (r * r)) ^ (8 * r ^ 7) := by positivity
  push_cast at hS ⊢
  rw [div_pow, Real.sq_sqrt (by positivity), hF, h2n]
  calc (2 ^ (8 * r ^ 7) * ∑ c : Fin (8 * r ^ 7) → Fin r → Fin r → Fin 2,
        approximationDefect (meanSquare c)) /
        (2 ^ (8 * r ^ 7) * (2 ^ (r * r)) ^ (8 * r ^ 7)) *
          (2 * (8 * (r : ℝ) ^ 7 * ((r : ℝ) ^ 2 + 1))) ≤
      2 ^ (8 * r ^ 7) * ((2 ^ (r * r)) ^ (8 * r ^ 7) * (M4 / (8 * (r : ℝ) ^ 7) ^ 3 +
        3 * M2 ^ 2 / (8 * (r : ℝ) ^ 7) ^ 2)) / (2 ^ (8 * r ^ 7) * (2 ^ (r * r)) ^ (8 * r ^ 7)) *
          (2 * (8 * (r : ℝ) ^ 7 * ((r : ℝ) ^ 2 + 1))) := by
        gcongr
    _ = 2 * ((r : ℝ) ^ 2 + 1) * (M4 / (8 * (r : ℝ) ^ 7) ^ 2 + 3 * M2 ^ 2 / (8 * (r : ℝ) ^ 7)) := by
        field_simp
    _ ≤ 2 * ((r : ℝ) ^ 2 + 1) * ((((r : ℝ) + 1) ^ 12 + 1) / (8 * (r : ℝ) ^ 7) ^ 2 +
        3 * (((r : ℝ) + 1) ^ 2) ^ 2 / (8 * (r : ℝ) ^ 7)) := by
        gcongr
    _ ≤ 10 := sum_moments_bound_blocks hx

theorem cor_cost_entropy_blocks (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Matrix (Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Fin 2) (Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ A : Finset (Fin (8 * r ^ 7 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 14 * Real.logb 2 r + 18 := by
  have hn : 8 * r ^ 7 * (r * r) + 8 * r ^ 7 = 8 * r ^ 7 * (r ^ 2 + 1) := by ring
  refine ⟨determinantUnitary hn, determinantUnitary_mem_unitaryGroup hn, fun A => ?_⟩
  have h := vonNeumannEntropy_choiVector_le (q := 2) two_pos (determinantUnitary hn)
    (determinantApproximant hn)
    (choiVector_norm two_pos (determinantUnitary_mem_unitaryGroup hn)) A
    (schmidtRankLE_approximantFunction hn A) (determinantApproximant_apply hn)
  have hb := frobeniusNorm_determinantUnitary_sub_bound_blocks hr hn
  have hR := logb_rank_le_blocks hr
  have hl : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one (by norm_num)
  rw [hl] at h
  simp only [mul_one] at h
  push_cast at h hb hR ⊢
  linarith

theorem rpow_one_div_eight_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 8 : ℝ)) ^ 8 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hx,
    show (1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

theorem rpow_three_div_eight_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 8 : ℝ)) ^ 8 = x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ (3 / 8 : ℝ)) 8, ← Real.rpow_mul hx,
    show (3 / 8 : ℝ) * ((8 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem rpow_neg_one_div_eight_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (-1 / 8 : ℝ)) ^ 8 = x⁻¹ := by
  rw [← Real.rpow_natCast (x ^ (-1 / 8 : ℝ)) 8, ← Real.rpow_mul hx,
    show (-1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

theorem le_of_le_of_le_eighth {X N P F C : ℝ} {b s : ℕ} (hX : 0 ≤ X) (hN : 0 ≤ N) (hP : 0 ≤ P)
    (hF : 0 < F) (hC : 0 ≤ C) (hbs : b ≤ 3 * s) (h1 : X ≤ 2 ^ b * (N * P / Real.sqrt F))
    (h2 : X ≤ N * (P * Real.sqrt C * (1 / 2) ^ s)) :
    X ≤ N * (P * C ^ (3 / 8 : ℝ) * F ^ (-1 / 8 : ℝ)) := by
  have hsF : Real.sqrt F ^ 2 = F := Real.sq_sqrt hF.le
  have hsC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  have hab : ((2 : ℝ) ^ b) ^ 2 * (((1 : ℝ) / 2) ^ s) ^ 6 ≤ 1 := by
    have h : ((2 : ℝ) ^ b) ^ 2 ≤ ((2 : ℝ) ^ s) ^ 6 := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((2 : ℝ) ^ b) ^ 2 * (((1 : ℝ) / 2) ^ s) ^ 6 ≤
        ((2 : ℝ) ^ s) ^ 6 * (((1 : ℝ) / 2) ^ s) ^ 6 :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := by
          rw [← mul_pow, ← mul_pow]
          norm_num
  have hY : 0 ≤ N * (P * C ^ (3 / 8 : ℝ) * F ^ (-1 / 8 : ℝ)) := by positivity
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hY ?_
  calc X ^ 8 = X ^ 2 * X ^ 6 := by ring
    _ ≤ (2 ^ b * (N * P / Real.sqrt F)) ^ 2 * (N * (P * Real.sqrt C * (1 / 2) ^ s)) ^ 6 :=
        mul_le_mul (pow_le_pow_left₀ hX h1 2) (pow_le_pow_left₀ hX h2 6) (by positivity)
          (by positivity)
    _ = (((2 : ℝ) ^ b) ^ 2 * (((1 : ℝ) / 2) ^ s) ^ 6) *
        (N ^ 8 * P ^ 8 * (Real.sqrt C ^ 2) ^ 3 / Real.sqrt F ^ 2) := by ring
    _ ≤ 1 * (N ^ 8 * P ^ 8 * (Real.sqrt C ^ 2) ^ 3 / Real.sqrt F ^ 2) :=
        mul_le_mul_of_nonneg_right hab (by positivity)
    _ = (N * (P * C ^ (3 / 8 : ℝ) * F ^ (-1 / 8 : ℝ))) ^ 8 := by
        rw [one_mul, hsC, hsF]
        simp only [mul_pow]
        rw [rpow_three_div_eight_pow hC, rpow_neg_one_div_eight_pow hF.le]
        ring

theorem norm_term_le_three_eighths {r : ℕ} (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1))
    (π : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1))))
    (V : Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x‖ ≤
      2 ^ (r ^ 10 * (r ^ 2 + 1)) * ((r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ) *
        (r.factorial : ℝ) ^ (-1 / 8 : ℝ)) := by
  have hK : 0 < r ^ 10 := pow_pos (by omega) _
  have hF : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 := norm_sum_star_permutation_mul_determinantOperator_le hn hK π V hV
  rw [sqrt_natCast_pow_ten] at h1
  obtain ⟨S, -, hsep, hcard⟩ := exists_separatedSet π
  have h2 := norm_sum_star_permutation_mul_le hn π V hV hsep
  rw [frobeniusNorm_determinantOperator hr hn, div_self (by positivity), mul_one] at h2
  have hsK : Real.sqrt (((r ^ 10 * (2 * r).choose r : ℕ) : ℝ)) =
      (r : ℝ) ^ 5 * Real.sqrt (((2 * r).choose r : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), sqrt_natCast_pow_ten]
  rw [hsK] at h2
  have hsqf := sqrt_two_pow_div_le (card_freeSet_add_le π hsep)
  have h2' := h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsqf (by positivity)) (by positivity))
  exact le_of_le_of_le_eighth (norm_nonneg _) (by positivity) (by positivity) hF
    (Nat.cast_nonneg _) hcard h1 h2'

theorem cor_cost_coefficient_three_eighths (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
            (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ≤ ∑ j, ‖c j‖ := by
  have hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1) := by ring
  refine ⟨determinantUnitary hn, determinantUnitary_mem_unitaryGroup hn, ?_⟩
  intro m π c V hV hΦ
  have hK : 0 < r ^ 10 := pow_pos (by omega) _
  have hN : (0 : ℝ) < 2 ^ (r ^ 10 * (r ^ 2 + 1)) := by positivity
  have hsN : (0 : ℝ) < Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) := Real.sqrt_pos.mpr hN
  set F : ℝ := (r.factorial : ℝ) with hFdef
  have hF0 : 0 < F := by rw [hFdef]; exact_mod_cast Nat.factorial_pos r
  set C : ℝ := (((2 * r).choose r : ℕ) : ℝ) with hCdef
  have hC0 : 0 < C := by rw [hCdef]; exact_mod_cast Nat.choose_pos (by omega)
  set δ : ℝ := (r : ℝ) ^ 5 * C ^ (3 / 8 : ℝ) * F ^ (-1 / 8 : ℝ)
  set U := determinantUnitary (r := r) hn
  set W := determinantOperator (r := r) hn
  set Φ := ∑ j, c j • (permutationOperator (π j) * productOperator (V j))
  have hlow : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (5 / 6) ≤
      ‖∑ y, ∑ x, star (W y x) * U y x‖ := by
    rw [sum_star_determinantOperator_mul hn, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => Real.sqrt_nonneg _))]
    have h := sum_sqrt_meanSquare_ge (r := r) hK
    have h1 := one_sub_le_of_two_le hr
    have e : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) = 2 ^ (r ^ 10) * (2 ^ (r * r)) ^ (r ^ 10) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (2 ^ (r * r)) ^ (r ^ 10) * (5 / 6 : ℝ) ≤ (2 ^ (r * r)) ^ (r ^ 10) *
        (1 - (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) / (2 * ((r ^ 10 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := h
  have hUΦ : frobeniusNorm (U - Φ) ≤ Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) / 3 := by
    rw [div_le_iff₀ hsN] at hΦ
    linarith
  have hfW := frobeniusNorm_determinantOperator hr hn
  have hsub : ∑ y, ∑ x, star (W y x) * (U - Φ) y x =
      ∑ y, ∑ x, star (W y x) * U y x - ∑ y, ∑ x, star (W y x) * Φ y x := by
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hΦexp : ∑ y, ∑ x, star (W y x) * Φ y x = ∑ j, c j * ∑ y, ∑ x,
      star (W y x) * (permutationOperator (q := 2) (π j) * productOperator (V j)) y x := by
    simp only [Φ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => by ring
  have hterm : ∀ j, ‖∑ y, ∑ x, star (W y x) *
      (permutationOperator (q := 2) (π j) * productOperator (V j)) y x‖ ≤
      2 ^ (r ^ 10 * (r ^ 2 + 1)) * δ := by
    intro j
    rw [norm_sum_star_mul_comm]
    exact norm_term_le_three_eighths hr hn (π j) (V j) (hV j)
  have hΦb : ‖∑ y, ∑ x, star (W y x) * Φ y x‖ ≤
      (∑ j, ‖c j‖) * (2 ^ (r ^ 10 * (r ^ 2 + 1)) * δ) := by
    rw [hΦexp, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hterm j) (norm_nonneg _)
  have hCS : ‖∑ y, ∑ x, star (W y x) * (U - Φ) y x‖ ≤
      2 ^ (r ^ 10 * (r ^ 2 + 1)) / 3 := by
    refine (norm_sum_star_mul_le_frobeniusNorm W (U - Φ)).trans ?_
    rw [hfW]
    calc Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) * frobeniusNorm (U - Φ) ≤
        Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) * (Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) / 3) :=
          mul_le_mul_of_nonneg_left hUΦ hsN.le
      _ = _ := by
          rw [mul_div_assoc', Real.mul_self_sqrt hN.le]
  have htri : ‖∑ y, ∑ x, star (W y x) * U y x‖ ≤
      ‖∑ y, ∑ x, star (W y x) * (U - Φ) y x‖ + ‖∑ y, ∑ x, star (W y x) * Φ y x‖ := by
    have : ∑ y, ∑ x, star (W y x) * U y x = ∑ y, ∑ x, star (W y x) * (U - Φ) y x +
        ∑ y, ∑ x, star (W y x) * Φ y x := by rw [hsub]; ring
    rw [this]
    exact norm_add_le _ _
  have hkey : 1 / 2 ≤ δ * ∑ j, ‖c j‖ := by
    have h := hlow.trans (htri.trans (add_le_add hCS hΦb))
    have h' : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (1 / 2) ≤
        (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (δ * ∑ j, ‖c j‖) := by nlinarith
    exact le_of_mul_le_mul_left h' hN
  have hF8 : 0 < F ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hF0 _
  have hinv : F ^ (-1 / 8 : ℝ) * F ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hF0]
    norm_num
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hD : (0 : ℝ) < 2 * (r : ℝ) ^ 5 * C ^ (3 / 8 : ℝ) :=
    mul_pos (mul_pos two_pos (pow_pos hr0 5)) (Real.rpow_pos_of_pos hC0 _)
  rw [div_le_iff₀ hD]
  set S := ∑ j, ‖c j‖
  have h := mul_le_mul_of_nonneg_right hkey (by positivity : (0 : ℝ) ≤ 2 * F ^ (1 / 8 : ℝ))
  calc F ^ (1 / 8 : ℝ) = 1 / 2 * (2 * F ^ (1 / 8 : ℝ)) := by ring
    _ ≤ (δ * S) * (2 * F ^ (1 / 8 : ℝ)) := h
    _ = S * (2 * (r : ℝ) ^ 5 * C ^ (3 / 8 : ℝ)) * (F ^ (-1 / 8 : ℝ) * F ^ (1 / 8 : ℝ)) := by
        simp only [δ]
        ring
    _ = _ := by rw [hinv, mul_one]

theorem succ_pow_forty_le {r : ℕ} (hr : 338 ≤ r) : (r + 1) ^ 40 ≤ 2 * r ^ 40 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hsq : (r + 1 + 1) * r ≤ (r + 1) ^ 2 := by
      have e : (r + 1 + 1) * r + 1 = (r + 1) ^ 2 := by ring
      omega
    have h1 : (r + 1 + 1) ^ 40 * r ^ 40 ≤ (r + 1) ^ 40 * (r + 1) ^ 40 := by
      calc (r + 1 + 1) ^ 40 * r ^ 40 = ((r + 1 + 1) * r) ^ 40 := by ring
        _ ≤ ((r + 1) ^ 2) ^ 40 := Nat.pow_le_pow_left hsq 40
        _ = (r + 1) ^ 40 * (r + 1) ^ 40 := by ring
    have h2 : (r + 1 + 1) ^ 40 * r ^ 40 ≤ 2 * (r + 1) ^ 40 * r ^ 40 := by
      calc (r + 1 + 1) ^ 40 * r ^ 40 ≤ (r + 1) ^ 40 * (r + 1) ^ 40 := h1
        _ ≤ (r + 1) ^ 40 * (2 * r ^ 40) := Nat.mul_le_mul_left _ ih
        _ = 2 * (r + 1) ^ 40 * r ^ 40 := by ring
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos (by omega) 40)

theorem sixty_four_mul_succ_pow_le {r : ℕ} (hr : 338 ≤ r) :
    64 * (r + 1) ^ 40 ≤ (r + 1) * r ^ 40 := by
  have h := succ_pow_forty_le hr
  calc 64 * (r + 1) ^ 40 ≤ 64 * (2 * r ^ 40) := Nat.mul_le_mul_left _ h
    _ = 128 * r ^ 40 := by ring
    _ ≤ (r + 1) * r ^ 40 := Nat.mul_le_mul_right _ (by omega)

theorem pow_mul_centralBinom_cube_lt_factorial {r : ℕ} (hr : 338 ≤ r) :
    256 * r ^ 40 * r.centralBinom ^ 3 < r.factorial := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by norm_num)]
    decide +kernel
  | succ r hr ih =>
    have hC : (r + 1).centralBinom ≤ 4 * r.centralBinom := by
      have h := Nat.succ_mul_centralBinom_succ r
      have h' : (r + 1) * (r + 1).centralBinom ≤ (r + 1) * (4 * r.centralBinom) := by
        rw [h, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left h' (by omega)
    have hC3 : (r + 1).centralBinom ^ 3 ≤ 64 * r.centralBinom ^ 3 := by
      calc (r + 1).centralBinom ^ 3 ≤ (4 * r.centralBinom) ^ 3 := Nat.pow_le_pow_left hC 3
        _ = 64 * r.centralBinom ^ 3 := by ring
    have h64 := sixty_four_mul_succ_pow_le hr
    rw [Nat.factorial_succ]
    calc 256 * (r + 1) ^ 40 * (r + 1).centralBinom ^ 3 ≤
        256 * (r + 1) ^ 40 * (64 * r.centralBinom ^ 3) := Nat.mul_le_mul_left _ hC3
      _ = 256 * r.centralBinom ^ 3 * (64 * (r + 1) ^ 40) := by ring
      _ ≤ 256 * r.centralBinom ^ 3 * ((r + 1) * r ^ 40) := Nat.mul_le_mul_left _ h64
      _ = (r + 1) * (256 * r ^ 40 * r.centralBinom ^ 3) := by ring
      _ < (r + 1) * r.factorial := Nat.mul_lt_mul_of_pos_left ih (by omega)

theorem cor_cost_three_eighths_gt_one {r : ℕ} (hr : 338 ≤ r) :
    1 < (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
      (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) := by
  have hF0 : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hC0 : (0 : ℝ) < (((2 * r).choose r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hD : (0 : ℝ) < 2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ) :=
    mul_pos (mul_pos two_pos (pow_pos hr0 5)) (Real.rpow_pos_of_pos hC0 _)
  rw [one_lt_div hD]
  refine lt_of_pow_lt_pow_left₀ 8 (Real.rpow_nonneg hF0.le _) ?_
  rw [rpow_one_div_eight_pow hF0.le, mul_pow, rpow_three_div_eight_pow hC0.le]
  have h := pow_mul_centralBinom_cube_lt_factorial hr
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : 256 * (r : ℝ) ^ 40 * (((2 * r).choose r : ℕ) : ℝ) ^ 3 < (r.factorial : ℝ) := by
    exact_mod_cast h
  calc (2 * (r : ℝ) ^ 5) ^ 8 * (((2 * r).choose r : ℕ) : ℝ) ^ 3 =
      256 * (r : ℝ) ^ 40 * (((2 * r).choose r : ℕ) : ℝ) ^ 3 := by ring
    _ < _ := h'

theorem frobeniusNorm_determinantOperator_blocks {r : ℕ} (hr : 2 ≤ r)
    (hn : 8 * r ^ 7 * (r * r) + 8 * r ^ 7 = 8 * r ^ 7 * (r ^ 2 + 1)) :
    frobeniusNorm (determinantOperator (r := r) hn) =
      Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1))) := by
  have hK : 0 < 8 * r ^ 7 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 7)
  have h := frobeniusNorm_sq_determinantOperator hn
  have e : (2 : ℝ) ^ (8 * r ^ 7) * (2 ^ (r * r)) ^ (8 * r ^ 7) =
      2 ^ (8 * r ^ 7 * (r ^ 2 + 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [sum_meanSquare hK, e] at h
  rw [← h, Real.sqrt_sq (frobeniusNorm_nonneg _)]

theorem one_sub_le_blocks {r : ℕ} (hr : 2 ≤ r) :
    5 / 6 ≤ 1 - (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) /
      (2 * ((8 * r ^ 7 : ℕ) : ℝ)) := by
  set M2 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 2
  have hM2 : M2 ≤ ((r : ℝ) + 1) ^ 2 := sum_blockWeight_mul_amplitudeDeviation_sq_le r
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h5 : (32 : ℝ) ≤ (r : ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 5
    norm_num at this
    linarith
  have hr2 : ((r : ℝ) + 1) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by nlinarith
  have h7 : (r : ℝ) ^ 2 * 32 ≤ (r : ℝ) ^ 2 * (r : ℝ) ^ 5 :=
    mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  have hK : (0 : ℝ) < 2 * ((8 * r ^ 7 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by linarith
    push_cast
    positivity
  have hd : M2 / (2 * ((8 * r ^ 7 : ℕ) : ℝ)) ≤ 1 / 6 := by
    rw [div_le_iff₀ hK]
    have e : ((8 * r ^ 7 : ℕ) : ℝ) = 8 * ((r : ℝ) ^ 2 * (r : ℝ) ^ 5) := by
      push_cast
      ring
    rw [e]
    linarith
  linarith

theorem norm_term_le_three_eighths_blocks {r : ℕ} (hr : 2 ≤ r)
    (hn : 8 * r ^ 7 * (r * r) + 8 * r ^ 7 = 8 * r ^ 7 * (r ^ 2 + 1))
    (π : Equiv.Perm (Fin (8 * r ^ 7 * (r ^ 2 + 1))))
    (V : Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x‖ ≤
      2 ^ (8 * r ^ 7 * (r ^ 2 + 1)) * (Real.sqrt (8 * (r : ℝ) ^ 7) *
        (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ) * (r.factorial : ℝ) ^ (-1 / 8 : ℝ)) := by
  have hK : 0 < 8 * r ^ 7 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 7)
  have hF : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hsK0 : Real.sqrt (((8 * r ^ 7 : ℕ) : ℝ)) = Real.sqrt (8 * (r : ℝ) ^ 7) := by
    congr 1
    push_cast
    ring
  have h1 := norm_sum_star_permutation_mul_determinantOperator_le hn hK π V hV
  rw [hsK0] at h1
  obtain ⟨S, -, hsep, hcard⟩ := exists_separatedSet π
  have h2 := norm_sum_star_permutation_mul_le hn π V hV hsep
  rw [frobeniusNorm_determinantOperator_blocks hr hn, div_self (by positivity), mul_one] at h2
  have hsK : Real.sqrt (((8 * r ^ 7 * (2 * r).choose r : ℕ) : ℝ)) =
      Real.sqrt (8 * (r : ℝ) ^ 7) * Real.sqrt (((2 * r).choose r : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), hsK0]
  rw [hsK] at h2
  have hsqf := sqrt_two_pow_div_le (card_freeSet_add_le π hsep)
  have h2' := h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsqf (by positivity)) (by positivity))
  exact le_of_le_of_le_eighth (norm_nonneg _) (by positivity) (by positivity) hF
    (Nat.cast_nonneg _) hcard h1 h2'

theorem cor_cost_blocks (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Matrix (Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Fin 2) (Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ A : Finset (Fin (8 * r ^ 7 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 14 * Real.logb 2 r + 18) ∧
      ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (8 * r ^ 7 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1))) ≤ 1 / 3 →
          (r.factorial : ℝ) ^ (1 / 8 : ℝ) / (2 * Real.sqrt (8 * (r : ℝ) ^ 7) *
            (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ≤ ∑ j, ‖c j‖ := by
  have hn : 8 * r ^ 7 * (r * r) + 8 * r ^ 7 = 8 * r ^ 7 * (r ^ 2 + 1) := by ring
  refine ⟨determinantUnitary hn, determinantUnitary_mem_unitaryGroup hn, fun A => ?_, ?_⟩
  · have h := vonNeumannEntropy_choiVector_le (q := 2) two_pos (determinantUnitary hn)
      (determinantApproximant hn)
      (choiVector_norm two_pos (determinantUnitary_mem_unitaryGroup hn)) A
      (schmidtRankLE_approximantFunction hn A) (determinantApproximant_apply hn)
    have hb := frobeniusNorm_determinantUnitary_sub_bound_blocks hr hn
    have hR := logb_rank_le_blocks hr
    have hl : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_ofNat]
      exact Real.logb_self_eq_one (by norm_num)
    rw [hl] at h
    simp only [mul_one] at h
    push_cast at h hb hR ⊢
    linarith
  intro m π c V hV hΦ
  have hK : 0 < 8 * r ^ 7 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 7)
  have hN : (0 : ℝ) < 2 ^ (8 * r ^ 7 * (r ^ 2 + 1)) := by positivity
  have hsN : (0 : ℝ) < Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1))) := Real.sqrt_pos.mpr hN
  set F : ℝ := (r.factorial : ℝ) with hFdef
  have hF0 : 0 < F := by rw [hFdef]; exact_mod_cast Nat.factorial_pos r
  set C : ℝ := (((2 * r).choose r : ℕ) : ℝ) with hCdef
  have hC0 : 0 < C := by rw [hCdef]; exact_mod_cast Nat.choose_pos (by omega)
  set δ : ℝ := Real.sqrt (8 * (r : ℝ) ^ 7) * C ^ (3 / 8 : ℝ) * F ^ (-1 / 8 : ℝ)
  set U := determinantUnitary (r := r) hn
  set W := determinantOperator (r := r) hn
  set Φ := ∑ j, c j • (permutationOperator (π j) * productOperator (V j))
  have hlow : (2 : ℝ) ^ (8 * r ^ 7 * (r ^ 2 + 1)) * (5 / 6) ≤
      ‖∑ y, ∑ x, star (W y x) * U y x‖ := by
    rw [sum_star_determinantOperator_mul hn, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => Real.sqrt_nonneg _))]
    have h := sum_sqrt_meanSquare_ge (r := r) hK
    have h1 := one_sub_le_blocks hr
    have e : (2 : ℝ) ^ (8 * r ^ 7 * (r ^ 2 + 1)) =
        2 ^ (8 * r ^ 7) * (2 ^ (r * r)) ^ (8 * r ^ 7) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (2 ^ (r * r)) ^ (8 * r ^ 7) * (5 / 6 : ℝ) ≤ (2 ^ (r * r)) ^ (8 * r ^ 7) *
        (1 - (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) / (2 * ((8 * r ^ 7 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := h
  have hUΦ : frobeniusNorm (U - Φ) ≤ Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1))) / 3 := by
    rw [div_le_iff₀ hsN] at hΦ
    linarith
  have hfW := frobeniusNorm_determinantOperator_blocks hr hn
  have hsub : ∑ y, ∑ x, star (W y x) * (U - Φ) y x =
      ∑ y, ∑ x, star (W y x) * U y x - ∑ y, ∑ x, star (W y x) * Φ y x := by
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hΦexp : ∑ y, ∑ x, star (W y x) * Φ y x = ∑ j, c j * ∑ y, ∑ x,
      star (W y x) * (permutationOperator (q := 2) (π j) * productOperator (V j)) y x := by
    simp only [Φ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => by ring
  have hterm : ∀ j, ‖∑ y, ∑ x, star (W y x) *
      (permutationOperator (q := 2) (π j) * productOperator (V j)) y x‖ ≤
      2 ^ (8 * r ^ 7 * (r ^ 2 + 1)) * δ := by
    intro j
    rw [norm_sum_star_mul_comm]
    exact norm_term_le_three_eighths_blocks hr hn (π j) (V j) (hV j)
  have hΦb : ‖∑ y, ∑ x, star (W y x) * Φ y x‖ ≤
      (∑ j, ‖c j‖) * (2 ^ (8 * r ^ 7 * (r ^ 2 + 1)) * δ) := by
    rw [hΦexp, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hterm j) (norm_nonneg _)
  have hCS : ‖∑ y, ∑ x, star (W y x) * (U - Φ) y x‖ ≤
      2 ^ (8 * r ^ 7 * (r ^ 2 + 1)) / 3 := by
    refine (norm_sum_star_mul_le_frobeniusNorm W (U - Φ)).trans ?_
    rw [hfW]
    calc Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1))) * frobeniusNorm (U - Φ) ≤
        Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1))) *
          (Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1))) / 3) :=
          mul_le_mul_of_nonneg_left hUΦ hsN.le
      _ = _ := by
          rw [mul_div_assoc', Real.mul_self_sqrt hN.le]
  have htri : ‖∑ y, ∑ x, star (W y x) * U y x‖ ≤
      ‖∑ y, ∑ x, star (W y x) * (U - Φ) y x‖ + ‖∑ y, ∑ x, star (W y x) * Φ y x‖ := by
    have : ∑ y, ∑ x, star (W y x) * U y x = ∑ y, ∑ x, star (W y x) * (U - Φ) y x +
        ∑ y, ∑ x, star (W y x) * Φ y x := by rw [hsub]; ring
    rw [this]
    exact norm_add_le _ _
  have hkey : 1 / 2 ≤ δ * ∑ j, ‖c j‖ := by
    have h := hlow.trans (htri.trans (add_le_add hCS hΦb))
    have h' : (2 : ℝ) ^ (8 * r ^ 7 * (r ^ 2 + 1)) * (1 / 2) ≤
        (2 : ℝ) ^ (8 * r ^ 7 * (r ^ 2 + 1)) * (δ * ∑ j, ‖c j‖) := by nlinarith
    exact le_of_mul_le_mul_left h' hN
  have hF8 : 0 < F ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hF0 _
  have hinv : F ^ (-1 / 8 : ℝ) * F ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hF0]
    norm_num
  have hD : (0 : ℝ) < 2 * Real.sqrt (8 * (r : ℝ) ^ 7) * C ^ (3 / 8 : ℝ) :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))) (Real.rpow_pos_of_pos hC0 _)
  rw [div_le_iff₀ hD]
  set S := ∑ j, ‖c j‖
  have h := mul_le_mul_of_nonneg_right hkey (by positivity : (0 : ℝ) ≤ 2 * F ^ (1 / 8 : ℝ))
  calc F ^ (1 / 8 : ℝ) = 1 / 2 * (2 * F ^ (1 / 8 : ℝ)) := by ring
    _ ≤ (δ * S) * (2 * F ^ (1 / 8 : ℝ)) := h
    _ = S * (2 * Real.sqrt (8 * (r : ℝ) ^ 7) * C ^ (3 / 8 : ℝ)) *
        (F ^ (-1 / 8 : ℝ) * F ^ (1 / 8 : ℝ)) := by
        simp only [δ]
        ring
    _ = _ := by rw [hinv, mul_one]

theorem frobeniusNorm_determinantUnitary_sub_bound_general {r K n : ℕ} (hK : 0 < K)
    (hn : K * (r * r) + K = n) :
    (frobeniusNorm (determinantUnitary hn - determinantApproximant hn) /
      Real.sqrt (2 ^ n)) ^ 2 * (2 * (n : ℝ)) ≤
        2 * ((r : ℝ) ^ 2 + 1) *
          ((((r : ℝ) + 1) ^ 12 + 1) / (K : ℝ) ^ 2 + 3 * ((r : ℝ) + 1) ^ 4 / K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set M2 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 2
  set M4 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 4
  have hM2le := sum_blockWeight_mul_amplitudeDeviation_sq_le r
  have hM4le := sum_blockWeight_mul_amplitudeDeviation_pow_four_le r
  have hM20 : 0 ≤ M2 := Finset.sum_nonneg fun X _ =>
    mul_nonneg (by unfold blockWeight; positivity) (sq_nonneg _)
  have hS := sum_approximationDefect_le (r := r) hK
  have hF := frobeniusNorm_sq_determinantUnitary_sub hn
  have h2n : (2 : ℝ) ^ n = 2 ^ K * (2 ^ (r * r)) ^ K := by
    rw [← hn, pow_add, mul_comm K, pow_mul, mul_comm]
  have hnR : (n : ℝ) = K * ((r : ℝ) ^ 2 + 1) := by
    rw [← hn]
    push_cast
    ring
  have hQ : (0 : ℝ) < 2 ^ K * (2 ^ (r * r)) ^ K := by positivity
  have hε : frobeniusNorm (determinantUnitary hn - determinantApproximant hn) ^ 2 /
      (2 ^ K * (2 ^ (r * r)) ^ K) ≤ M4 / (K : ℝ) ^ 3 + 3 * M2 ^ 2 / (K : ℝ) ^ 2 := by
    rw [hF, div_le_iff₀ hQ]
    calc 2 ^ K * ∑ c : Fin K → Fin r → Fin r → Fin 2, approximationDefect (meanSquare c)
        ≤ 2 ^ K * ((2 ^ (r * r)) ^ K * (M4 / (K : ℝ) ^ 3 + 3 * M2 ^ 2 / (K : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = (M4 / (K : ℝ) ^ 3 + 3 * M2 ^ 2 / (K : ℝ) ^ 2) * (2 ^ K * (2 ^ (r * r)) ^ K) := by
          ring
  have hk : (K : ℝ) * (K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hK'.ne'
  have hM2sq : M2 ^ 2 ≤ ((r : ℝ) + 1) ^ 4 := by
    calc M2 ^ 2 ≤ (((r : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ hM20 hM2le 2
      _ = ((r : ℝ) + 1) ^ 4 := by ring
  have t1 : M4 / (K : ℝ) ^ 2 ≤ (((r : ℝ) + 1) ^ 12 + 1) / (K : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hM4le (by positivity)
  have t2 : 3 * M2 ^ 2 / (K : ℝ) ≤ 3 * ((r : ℝ) + 1) ^ 4 / K :=
    div_le_div_of_nonneg_right (by linarith) hK'.le
  rw [div_pow, Real.sq_sqrt (by positivity), h2n, hnR]
  calc frobeniusNorm (determinantUnitary hn - determinantApproximant hn) ^ 2 /
        (2 ^ K * (2 ^ (r * r)) ^ K) * (2 * ((K : ℝ) * ((r : ℝ) ^ 2 + 1))) ≤
      (M4 / (K : ℝ) ^ 3 + 3 * M2 ^ 2 / (K : ℝ) ^ 2) * (2 * ((K : ℝ) * ((r : ℝ) ^ 2 + 1))) :=
        mul_le_mul_of_nonneg_right hε (by positivity)
    _ = 2 * ((r : ℝ) ^ 2 + 1) * (M4 / (K : ℝ) ^ 2 + 3 * M2 ^ 2 / K) := by
        linear_combination (2 * ((r : ℝ) ^ 2 + 1) *
          (M4 * ((K : ℝ)⁻¹) ^ 2 + 3 * M2 ^ 2 * (K : ℝ)⁻¹)) * hk
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity)

theorem cor_cut_entropy_general {r K n : ℕ} (hK : 0 < K) (hn : K * (r * r) + K = n)
    (A : Finset (Fin n)) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector (determinantUnitary hn))
      (A.disjSum A)) ≤
        1 + Real.logb 2 ((1 + K * (((2 * r).choose r : ℕ) : ℝ) ^ 2) * K *
          (((2 * r).choose r : ℕ) : ℝ)) +
        2 * ((r : ℝ) ^ 2 + 1) *
          ((((r : ℝ) + 1) ^ 12 + 1) / (K : ℝ) ^ 2 + 3 * ((r : ℝ) + 1) ^ 4 / K) := by
  have h := vonNeumannEntropy_choiVector_le (q := 2) two_pos (determinantUnitary hn)
    (determinantApproximant hn)
    (choiVector_norm two_pos (determinantUnitary_mem_unitaryGroup hn)) A
    (schmidtRankLE_approximantFunction hn A) (determinantApproximant_apply hn)
  have hb := frobeniusNorm_determinantUnitary_sub_bound_general hK hn
  have hl : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one (by norm_num)
  have e : (1 + (K : ℝ) * (((2 * r).choose r : ℕ) : ℝ) ^ 2) * K *
      (((2 * r).choose r : ℕ) : ℝ) =
        (((1 + K * ((2 * r).choose r * (2 * r).choose r)) * (K * (2 * r).choose r) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e]
  rw [hl, mul_one, Nat.cast_ofNat] at h
  linarith

end P0019
