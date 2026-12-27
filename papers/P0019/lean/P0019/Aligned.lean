module

public import P0019.Cost

@[expose] public section

namespace P0019

open B0077
open scoped Matrix.Norms.Frobenius

theorem cor_cost_three_eighths_aligned (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) ∧
      ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
            (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ≤ ∑ j, ‖c j‖ := by
  have hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1) := by ring
  refine ⟨determinantUnitary hn, determinantUnitary_mem_unitaryGroup hn,
    fun A => vonNeumannEntropy_choiVector_determinantUnitary_le hr hn A, ?_⟩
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

theorem cor_cost_three_eighths_matching (r : ℕ) (hr : 2 ≤ r)
    (hup : ∀ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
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
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r) :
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
          (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
            (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ≤ ∑ j, ‖c j‖) ∧
      ∃ (π : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧
        (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r := by
  obtain ⟨U, hU, hA, hlow⟩ := cor_cost_three_eighths_aligned r hr
  exact ⟨U, hU, hA, hlow, hup U hU hA⟩

theorem choose_rpow_le_two_pow (r : ℕ) :
    (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ) ≤ 2 ^ r := by
  have hC4 : (2 * r).choose r ≤ 2 ^ (2 * r) := by
    rw [← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    exact Nat.centralBinom_le_four_pow r
  have hC3 : ((2 * r).choose r) ^ 3 ≤ (2 ^ r) ^ 8 := by
    calc ((2 * r).choose r) ^ 3 ≤ (2 ^ (2 * r)) ^ 3 := Nat.pow_le_pow_left hC4 3
      _ = 2 ^ (6 * r) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (8 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ r) ^ 8 := by rw [← pow_mul]; ring_nf
  have hC0 : (0 : ℝ) ≤ (((2 * r).choose r : ℕ) : ℝ) := Nat.cast_nonneg _
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
  rw [rpow_three_div_eight_pow hC0]
  exact_mod_cast hC3

theorem factorial_bound_le_three_eighths_bound (r : ℕ) (hr : 2 ≤ r) :
    (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) ≤
      (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
        (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hF1 : (1 : ℝ) ≤ r.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos r)
  have hF0 : (0 : ℝ) < r.factorial := by linarith
  have hC0 : (0 : ℝ) < (((2 * r).choose r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hF16 : (1 : ℝ) ≤ (r.factorial : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hF1 (by norm_num)
  have hF8 : (r.factorial : ℝ) ^ (1 / 8 : ℝ) =
      (r.factorial : ℝ) ^ (1 / 16 : ℝ) * (r.factorial : ℝ) ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hF0]
    norm_num
  have hC := choose_rpow_le_two_pow r
  have hP : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [div_le_div_iff₀ (mul_pos (by positivity) (pow_pos hr0 5))
    (mul_pos (mul_pos two_pos (pow_pos hr0 5)) (Real.rpow_pos_of_pos hC0 _)), hF8]
  have h1 : (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ) ≤
      (r.factorial : ℝ) ^ (1 / 16 : ℝ) * 2 ^ r :=
    hC.trans (le_mul_of_one_le_left hP.le hF16)
  have h2 : 2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ) ≤
      (r.factorial : ℝ) ^ (1 / 16 : ℝ) * (2 ^ (r + 1) * r ^ 5) := by
    calc 2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ) ≤
        2 * (r : ℝ) ^ 5 * ((r.factorial : ℝ) ^ (1 / 16 : ℝ) * 2 ^ r) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (r.factorial : ℝ) ^ (1 / 16 : ℝ) * (2 ^ (r + 1) * r ^ 5) := by
          rw [pow_succ]
          ring
  calc (r.factorial : ℝ) ^ (1 / 16 : ℝ) *
        (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ≤
      (r.factorial : ℝ) ^ (1 / 16 : ℝ) *
        ((r.factorial : ℝ) ^ (1 / 16 : ℝ) * (2 ^ (r + 1) * r ^ 5)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem cor_cost_coefficient_three_eighths_factorial (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) ≤
            (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
              (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ∧
          (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
            (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ≤ ∑ j, ‖c j‖ := by
  obtain ⟨U, hU, hlow⟩ := cor_cost_coefficient_three_eighths r hr
  exact ⟨U, hU, fun m π c V hV hΦ =>
    ⟨factorial_bound_le_three_eighths_bound r hr, hlow m π c V hV hΦ⟩⟩

theorem logb_three_eighths_bound_ge (c : ℝ) (hc : c < 1 / 8) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      c * r * Real.logb 2 r ≤ Real.logb 2 ((r.factorial : ℝ) ^ (1 / 8 : ℝ) /
        (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ))) := by
  have hε : 0 < 1 / 8 - c := by linarith
  refine ⟨max 2 ⌈Real.exp (7 / (1 / 8 - c))⌉₊, le_max_left _ _, fun r hr => ?_⟩
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hrexp : Real.exp (7 / (1 / 8 - c)) ≤ r := by
    have h := (le_max_right 2 ⌈Real.exp (7 / (1 / 8 - c))⌉₊).trans hr
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hlogr : 7 / (1 / 8 - c) ≤ Real.log r := (Real.le_log_iff_exp_le hr0).mpr hrexp
  have h7 : 7 ≤ Real.log r * (1 / 8 - c) := (div_le_iff₀ hε).mp hlogr
  have hlogF := log_factorial_ge r (by omega)
  set F : ℝ := (r.factorial : ℝ) with hFdef
  set C : ℝ := (((2 * r).choose r : ℕ) : ℝ) with hCdef
  have hF0 : 0 < F := by rw [hFdef]; exact_mod_cast Nat.factorial_pos r
  have hC0 : 0 < C := by rw [hCdef]; exact_mod_cast Nat.choose_pos (by omega)
  have hC4 : C ≤ 2 ^ (2 * r) := by
    have h : (2 * r).choose r ≤ 2 ^ (2 * r) := by
      rw [← Nat.centralBinom_eq_two_mul_choose, pow_mul]
      exact Nat.centralBinom_le_four_pow r
    rw [hCdef]
    exact_mod_cast h
  have hlogC : Real.log C ≤ 2 * r * Real.log 2 := by
    have h := Real.log_le_log hC0 hC4
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog2 := Real.log_two_lt_d9
  have hl := Real.log_pos one_lt_two
  have hlogr' : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  have hr5 : (0 : ℝ) < 2 * (r : ℝ) ^ 5 := mul_pos two_pos (pow_pos hr0 5)
  have hB : Real.log (F ^ (1 / 8 : ℝ) / (2 * (r : ℝ) ^ 5 * C ^ (3 / 8 : ℝ))) =
      1 / 8 * Real.log F - (Real.log 2 + 5 * Real.log r + 3 / 8 * Real.log C) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hF0 _).ne'
        (mul_pos hr5 (Real.rpow_pos_of_pos hC0 _)).ne', Real.log_rpow hF0,
      Real.log_mul hr5.ne' (Real.rpow_pos_of_pos hC0 _).ne',
      Real.log_mul (by norm_num) (pow_pos hr0 5).ne', Real.log_pow, Real.log_rpow hC0]
    push_cast
    ring
  rw [Real.logb, Real.logb, ← mul_div_assoc, div_le_div_iff_of_pos_right hl, hB]
  have hmul := mul_le_mul_of_nonneg_left h7 hr0.le
  have hlr3 := mul_le_mul_of_nonneg_left hlog3 hr0.le
  have hlr2 := mul_le_mul_of_nonneg_left hlog2.le hr0.le
  linarith

theorem cor_cost_coefficient_order :
    ∃ U : ∀ r : ℕ,
      Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      (∀ r, 2 ≤ r → U r ∈ Matrix.unitaryGroup _ ℂ ∧
        ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (a : Fin m → ℂ)
          (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
          (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
          frobeniusNorm (U r - ∑ j, a j • (permutationOperator (π j) * productOperator (V j))) /
              Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
            (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
              (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ≤ ∑ j, ‖a j‖) ∧
      ∀ c : ℝ, c < 1 / 8 → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
        ∀ (m : ℕ) (π : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (a : Fin m → ℂ)
          (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
          (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
          frobeniusNorm (U r - ∑ j, a j • (permutationOperator (π j) * productOperator (V j))) /
              Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
            c * r * Real.logb 2 r ≤ Real.logb 2 (∑ j, ‖a j‖) := by
  obtain ⟨U, hU⟩ : ∃ U : ∀ r : ℕ,
      Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      ∀ r (hr : 2 ≤ r), U r = (cor_cost_coefficient_three_eighths r hr).choose :=
    ⟨fun r => if hr : 2 ≤ r then (cor_cost_coefficient_three_eighths r hr).choose else 1,
      fun r hr => dite_eq_left hr⟩
  refine ⟨U, fun r hr => ?_, fun c hc => ?_⟩
  · rw [hU r hr]
    exact (cor_cost_coefficient_three_eighths r hr).choose_spec
  obtain ⟨r₀, hr₀, h⟩ := logb_three_eighths_bound_ge c hc
  refine ⟨r₀, fun r hr m π a V hV hΦ => ?_⟩
  have hr2 : 2 ≤ r := hr₀.trans hr
  rw [hU r hr2] at hΦ
  have hlow := (cor_cost_coefficient_three_eighths r hr2).choose_spec.2 m π a V hV hΦ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hC0 : (0 : ℝ) < (((2 * r).choose r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hB0 : (0 : ℝ) < (r.factorial : ℝ) ^ (1 / 8 : ℝ) /
      (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) :=
    div_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos r) _)
      (mul_pos (mul_pos two_pos (pow_pos hr0 5)) (Real.rpow_pos_of_pos hC0 _))
  exact (h r hr).trans (Real.logb_le_logb_of_le (by norm_num) hB0 hlow)

end P0019
