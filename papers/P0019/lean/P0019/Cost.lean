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

end P0019
