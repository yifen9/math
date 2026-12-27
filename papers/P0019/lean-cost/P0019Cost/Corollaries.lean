module

public import P0019Cost.Theorems

@[expose] public section

namespace P0019Cost

open B0077 B0150 Matrix Filter Topology

open scoped Matrix.Norms.Frobenius

theorem smul_mem_unitaryGroup_of_norm_eq_one {m : Type*} [Fintype m] [DecidableEq m] {u : ℂ}
    (hu : ‖u‖ = 1) {W : Matrix m m ℂ} (hW : W ∈ Matrix.unitaryGroup m ℂ) :
    u • W ∈ Matrix.unitaryGroup m ℂ := by
  have h1 : u * star u = 1 := by
    change u * (starRingEnd ℂ) u = 1
    rw [Complex.mul_conj', hu]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mem_unitaryGroup_iff.mp hW, h1, one_smul]

theorem cor_coefficient_sum_ge {q n : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (π : Equiv.Perm (Fin n)) {M : ℕ} (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ)
    (hV : ∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) {ε : ℝ}
    (herr : frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
      Real.sqrt (q ^ n) ≤ ε) (hε : ε < 1) :
    0 < M ∧ 1 - ε ≤ ∑ a, ‖c a‖ := by
  have hs : 0 < Real.sqrt ((q : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hnorm : ∀ {W : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ},
      W ∈ Matrix.unitaryGroup _ ℂ → frobeniusNorm W = Real.sqrt ((q : ℝ) ^ n) := by
    intro W hW
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg W), B0077.frobeniusNorm_sq_of_mem_unitaryGroup hW]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hY : frobeniusNorm (permutationOperator π * ∑ a, c a • productOperator (V a)) ≤
      (∑ a, ‖c a‖) * Real.sqrt ((q : ℝ) ^ n) := by
    rw [frobeniusNorm_permutationOperator_mul, Finset.sum_mul]
    refine (B0150.frobeniusNorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    rw [B0150.frobeniusNorm_smul, hnorm (productOperator_mem_unitaryGroup (hV a))]
  have htri := B0077.frobeniusNorm_sub_le U
    (permutationOperator π * ∑ a, c a • productOperator (V a)) 0
  rw [sub_zero, sub_zero, hnorm hU] at htri
  have he := (div_le_iff₀ hs).mp herr
  have hS : 1 - ε ≤ ∑ a, ‖c a‖ := by
    have h : (1 - ε) * Real.sqrt ((q : ℝ) ^ n) ≤ (∑ a, ‖c a‖) * Real.sqrt ((q : ℝ) ^ n) := by
      linarith
    exact le_of_mul_le_mul_right h hs
  refine ⟨Nat.pos_of_ne_zero fun hM => ?_, hS⟩
  subst hM
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hS
  linarith

theorem cor_coefficient_cost_positive : ∀ q : ℕ, 2 ≤ q →
    ∀ n : ℕ, 0 < n → ∀ U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ →
      ∃ π : Equiv.Perm (Fin n), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (M : ℕ) (t : ℝ) (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          0 < M ∧ 0 < t ∧ 1 - ε ≤ M * t ∧
          (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          frobeniusNorm (U - permutationOperator π * ∑ a, (t : ℂ) • productOperator (V a)) /
              Real.sqrt (q ^ n) ≤ ε ∧
          Real.logb 2 (1 + M + M * t) ≤
            138000000 * q * Real.logb 2 q * (1 + averageLeastChoiEntropy U *
              Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 +
                Real.logb 2 (1 / ε)) := by
  intro q hq n hn U hU
  obtain ⟨π, hπ⟩ := cor_coefficient_cost_upper q hq n U hU
  refine ⟨π, fun ε h0 h1 => ?_⟩
  obtain ⟨M, c, V, heq, hV, herr, hcost⟩ := hπ ε h0 h1
  obtain ⟨hM, hS⟩ := cor_coefficient_sum_ge (by omega) hU π c V hV herr h1
  have hsum : ∑ a, ‖c a‖ = M * ‖c ⟨0, hM⟩‖ := by
    rw [Finset.sum_congr rfl fun a _ => heq a ⟨0, hM⟩, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have ht0 : 0 < ‖c ⟨0, hM⟩‖ :=
    pos_of_mul_pos_right (by rw [← hsum]; linarith) (Nat.cast_nonneg M)
  have htc : ((‖c ⟨0, hM⟩‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hu : ∀ a, ‖c a / ((‖c ⟨0, hM⟩‖ : ℝ) : ℂ)‖ = 1 := fun a => by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, heq a ⟨0, hM⟩,
      div_self ht0.ne']
  refine ⟨M, ‖c ⟨0, hM⟩‖,
    fun a i => (if i = ⟨0, hn⟩ then c a / ((‖c ⟨0, hM⟩‖ : ℝ) : ℂ) else 1) • V a i,
    hM, ht0, by rw [← hsum]; exact hS, fun a i => ?_, ?_, ?_⟩
  · beta_reduce
    split_ifs
    · exact smul_mem_unitaryGroup_of_norm_eq_one (hu a) (hV a i)
    · rw [one_smul]
      exact hV a i
  · have hprod : ∀ a, ((‖c ⟨0, hM⟩‖ : ℝ) : ℂ) • productOperator
        (fun i => (if i = ⟨0, hn⟩ then c a / ((‖c ⟨0, hM⟩‖ : ℝ) : ℂ) else 1) • V a i) =
          c a • productOperator (V a) := fun a => by
      rw [productOperator_smul, Finset.prod_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _),
        smul_smul, mul_div_cancel₀ _ htc]
    simp only [hprod]
    exact herr
  · rw [← hsum]
    exact hcost

theorem cor_no_linear_cost_terms : ¬ ∃ K : ℝ,
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
    ∃ (m : ℕ) (π : Fin m → Equiv.Perm (Fin n)) (c : Fin m → ℂ)
      (V : Fin m → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (V j))) /
          Real.sqrt (2 ^ n) ≤ 1 / 3 ∧
      Real.logb 2 (1 + ∑ j, ‖c j‖) ≤ K * (1 + averageLeastChoiEntropy U) := by
  rintro ⟨K, hK⟩
  obtain ⟨k, hk⟩ := exists_nat_ge K
  obtain ⟨m, hm⟩ : ∃ m, m = 1664 * k + 200 := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = 2 ^ m := ⟨_, rfl⟩
  have hr : 2 ≤ r := by
    rw [hrdef]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨U, hU, hent, hlow⟩ := cor_cost_family_witness r hr
  obtain ⟨M, π, c, V, hV, herr, hcost⟩ := hK _ U hU
  obtain ⟨hE0, hE32, -⟩ := averageLeastChoiEntropy_mul_logb_le hr hU hent
  have hlow' := hlow M π c V hV herr
  set X := ∑ j, ‖c j‖ with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcost' : Real.logb 2 (1 + X) ≤ ((k * (1 + 52 * r) : ℕ) : ℝ) := by
    refine hcost.trans ?_
    push_cast
    have h1 : K * (1 + averageLeastChoiEntropy U) ≤ k * (1 + averageLeastChoiEntropy U) :=
      mul_le_mul_of_nonneg_right hk (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hE32 hk0, mul_nonneg hk0 (by positivity : (0 : ℝ) ≤ r)]
  have hXle : X ≤ ((2 ^ (k * (1 + 52 * r)) : ℕ) : ℝ) := by
    have hpos : 0 < 1 + X := by positivity
    have h1 : 1 + X ≤ (2 : ℝ) ^ (((k * (1 + 52 * r) : ℕ) : ℝ)) := by
      rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hpos]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost'
    rw [Real.rpow_natCast] at h1
    push_cast
    linarith
  have hY : ((r.factorial : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤
      ((2 ^ (r + 1) * r ^ 5 * 2 ^ (k * (1 + 52 * r)) : ℕ) : ℝ) := by
    have hD : (0 : ℝ) < 2 ^ (r + 1) * (r : ℝ) ^ 5 := by positivity
    have h1 := (div_le_iff₀ hD).mp (hlow'.trans hXle)
    push_cast at h1 ⊢
    linarith
  have hY16 : ((r.factorial : ℕ) : ℝ) ≤
      ((2 ^ (r + 1) * r ^ 5 * 2 ^ (k * (1 + 52 * r)) : ℕ) : ℝ) ^ 16 := by
    have h0 : (0 : ℝ) ≤ ((r.factorial : ℕ) : ℝ) ^ (1 / 16 : ℝ) := by positivity
    have h1 := pow_le_pow_left₀ h0 hY 16
    rwa [← Real.rpow_natCast (((r.factorial : ℕ) : ℝ) ^ (1 / 16 : ℝ)),
      ← Real.rpow_mul (by positivity),
      show (1 / 16 : ℝ) * ((16 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hnat : r.factorial ≤ (2 ^ (r + 1) * r ^ 5 * 2 ^ (k * (1 + 52 * r))) ^ 16 := by
    exact_mod_cast hY16
  have := two_pow_lt_factorial k
  rw [← hm, ← hrdef] at this
  exact absurd hnat (not_le.mpr this)

theorem cor_cost_blocks_upper (r : ℕ) (hr : 2 ≤ r) :
    ∀ U : Matrix (Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Fin 2) (Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ →
      (∀ A : Finset (Fin (8 * r ^ 7 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 14 * Real.logb 2 r + 18) →
      ∃ (π : Equiv.Perm (Fin (8 * r ^ 7 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin (8 * r ^ 7 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧
        (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (2 ^ (8 * r ^ 7 * (r ^ 2 + 1))) ≤ 1 / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r := by
  have hA := coefficientCost_le 2 le_rfl
  set K : ℝ := 138000000 * ((2 : ℕ) : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ) with hKdef
  have hK2 : K = 2 * 138000000 := by
    rw [hKdef, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    ring
  have hK : 0 < K := by rw [hK2]; norm_num
  intro U hU hent
  obtain ⟨σ, hσ⟩ := hA _ U hU
  obtain ⟨M, c, V, heq, hV, herr, hcost⟩ := hσ (1 / 3) (by norm_num) (by norm_num)
  refine ⟨σ, M, c, V, heq, hV, by simpa only [Nat.cast_ofNat] using herr, hcost.trans ?_⟩
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hL1 : 1 ≤ Real.logb 2 r := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hr'
  have hLr := logb_two_le_natCast r (by omega)
  have hE0 := averageLeastChoiEntropy_nonneg (by norm_num : 0 < 2) hU
  have hE32 : averageLeastChoiEntropy U ≤ 32 * r :=
    (averageLeastChoiEntropy_le hent).trans (by linarith)
  have h34 := mul_logb_two_add_div_le (8 * r ^ 7 * (r ^ 2 + 1)) hE0 hE32
  have hnat : 8 * r ^ 7 * (r ^ 2 + 1) ≤ r ^ 10 * (r ^ 2 + 1) := by
    have h3 : 8 ≤ r ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
    have e : r ^ 10 = r ^ 3 * r ^ 7 := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
  have hcast : ((8 * r ^ 7 * (r ^ 2 + 1) : ℕ) : ℝ) ≤ ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h14 : Real.logb 2 (2 + ((8 * r ^ 7 * (r ^ 2 + 1) : ℕ) : ℝ)) ≤ 14 * Real.logb 2 r :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)).trans (logb_two_add_le hr)
  have hΛ : averageLeastChoiEntropy U *
      Real.logb 2 (2 + ((8 * r ^ 7 * (r ^ 2 + 1) : ℕ) : ℝ) / averageLeastChoiEntropy U) ≤
        448 * r * Real.logb 2 r + 2 := by
    refine h34.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h14 (by linarith : (0 : ℝ) ≤ 32 * r)]
  have h3 : Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
    have e : (1 : ℝ) / (1 / 3) = 3 := by norm_num
    rw [e]
    calc Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
      _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have e9 : ∀ x : ℝ, x / (1 / 3) ^ 2 = 9 * x := fun x => by ring
  have hrL : 2 * 1 ≤ (r : ℝ) * Real.logb 2 r := mul_le_mul hr' hL1 (by norm_num) (by linarith)
  calc K * (1 + averageLeastChoiEntropy U *
        Real.logb 2 (2 + ((8 * r ^ 7 * (r ^ 2 + 1) : ℕ) : ℝ) / averageLeastChoiEntropy U) /
          (1 / 3) ^ 2 + Real.logb 2 (1 / (1 / 3)))
      ≤ K * (1 + 9 * (448 * r * Real.logb 2 r + 2) + 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        rw [e9]
        linarith
    _ ≤ 4043 * K * r * Real.logb 2 r := by
        linarith [mul_le_mul_of_nonneg_left hrL hK.le]
    _ ≤ 1120000000000 * r * Real.logb 2 r := by
        rw [hK2]
        nlinarith

theorem cor_cost_family_entropy
    (hasym : ∀ r : ℕ, 2 ^ 40 ≤ r → (2 : ℝ) ^ (1 / 32 * r * Real.logb 2 r) ≤
      (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5))
    (r : ℕ) (hr : 2 ^ 40 ≤ r) :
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
      (r : ℝ) / 2 ^ 42 ≤ averageLeastChoiEntropy U ∧ averageLeastChoiEntropy U ≤ 32 * r := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  obtain ⟨U, hU, hent, hlow, -⟩ := cor_cost_family_sharp hasym r hr
  obtain ⟨hE0, hE32, -⟩ := averageLeastChoiEntropy_mul_logb_le hr2 hU hent
  refine ⟨U, hU, hent, hlow, ?_, hE32⟩
  have hA := coefficientCost_le 2 le_rfl
  set K : ℝ := 138000000 * ((2 : ℕ) : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ) with hKdef
  have hK2 : K = 276000000 := by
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
  have hup : 1 / 32 * r * l ≤ 276000000 * (21 + 126 * e * l) := by
    refine hl.trans (hcost.trans ?_)
    rw [hK2, e9]
    nlinarith
  have hrl : (2 : ℝ) ^ 40 * 40 ≤ r * l := mul_le_mul hr' hl40 (by norm_num) (by positivity)
  have hmul : (r : ℝ) * l ≤ (64 * 276000000 * 126 * e) * l := by
    norm_num at hrl ⊢
    linarith
  have hlpos : 0 < l := by linarith
  have hre := le_of_mul_le_mul_right hmul hlpos
  rw [div_le_iff₀ (by positivity)]
  norm_num at hre ⊢
  linarith

theorem cor_cost_three_eighths_matching (r : ℕ) (hr : 2 ≤ r)
    (h : ∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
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
            (2 * (r : ℝ) ^ 5 * (((2 * r).choose r : ℕ) : ℝ) ^ (3 / 8 : ℝ)) ≤ ∑ j, ‖c j‖) :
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
  obtain ⟨U, hU, hA, hL⟩ := h
  exact ⟨U, hU, hA, hL, cor_cost_family_upper r hr U hU hA⟩

theorem cor_fixed_bases_no_basis_bound (c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, ∀ b : Fin (n + 1) → Fin 2 → Fin 2 → ℂ,
      (∀ i k l, star (b i k) ⬝ᵥ b i l = if k = l then 1 else 0) →
      ((n + 1 : ℕ) : ℝ) * (Real.binEntropy (min (1 - 1 / (2 : ℝ))
          (c * averageEntanglementEntropy (D := fun _ => 2) (controlledHadamardState n) /
            ((n + 1 : ℕ) : ℝ))) / Real.log 2 +
        min (1 - 1 / (2 : ℝ))
          (c * averageEntanglementEntropy (D := fun _ => 2) (controlledHadamardState n) /
            ((n + 1 : ℕ) : ℝ)) * Real.logb 2 ((2 : ℝ) - 1)) <
        shannonEntropy (fun x : Fin (n + 1) → Fin 2 =>
          ‖star (productVector (D := fun _ => 2) (fun i => b i (x i))) ⬝ᵥ
            controlledHadamardState n‖ ^ 2) := by
  let x : ℕ → ℝ := fun n => min (1 - 1 / (2 : ℝ))
    (c * averageEntanglementEntropy (D := fun _ => 2) (controlledHadamardState n) /
      ((n + 1 : ℕ) : ℝ))
  have hE0 : ∀ n, 0 ≤ averageEntanglementEntropy (D := fun _ => 2) (controlledHadamardState n) :=
    fun n => averageEntanglementEntropy_nonneg _ (cor_fixed_bases_state n).1
  have hx0 : ∀ n, 0 ≤ x n := fun n =>
    le_min (by norm_num) (div_nonneg (mul_nonneg hc.le (hE0 n)) (Nat.cast_nonneg _))
  have hx1 : ∀ n, x n ≤ c * (1 / ((n : ℝ) + 1)) := fun n => by
    refine (min_le_right _ _).trans ?_
    rw [mul_one_div]
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le (cor_fixed_bases_average n))
      (by positivity)
  have hlim : Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
    rwa [mul_zero] at h
  have hxt : Tendsto x atTop (𝓝 0) := squeeze_zero hx0 hx1 hlim
  have hbt : Tendsto (fun n => Real.binEntropy (x n)) atTop (𝓝 0) := by
    have h := (Real.binEntropy_continuous.tendsto 0).comp hxt
    rwa [Real.binEntropy_zero] at h
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev : ∀ᶠ n in atTop, Real.binEntropy (x n) < Real.log 2 / 4 :=
    hbt.eventually (gt_mem_nhds (div_pos hlog (by norm_num)))
  obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  refine ⟨n, fun b hb => ?_⟩
  have hlow := cor_fixed_bases_lower n b hb
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one, mul_zero, add_zero]
  change ((n + 1 : ℕ) : ℝ) * (Real.binEntropy (x n) / Real.log 2) < _
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlt : ((n + 1 : ℕ) : ℝ) * (Real.binEntropy (x n) / Real.log 2) < (n : ℝ) / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ hlog]
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < n + 1),
      mul_le_mul_of_nonneg_right hn1' hlog.le]
  linarith

theorem mul_logb_two_add_inv_le {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t * Real.logb 2 (2 + t⁻¹) ∧
      t * Real.logb 2 (2 + t⁻¹) ≤ (2 * t ^ 2 + Real.negMulLog t) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl0 : 0 ≤ Real.logb 2 (2 + t⁻¹) :=
    Real.logb_nonneg one_lt_two (by have := inv_nonneg.mpr ht; linarith)
  refine ⟨mul_nonneg ht hl0, ?_⟩
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · rw [Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right hlog2]
    have e1 : 2 + t⁻¹ = (2 * t + 1) / t := by field_simp
    rw [e1, Real.log_div (by positivity) h0.ne', Real.negMulLog]
    have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * t + 1)
    nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]

theorem tendsto_log_add_one_div :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, pow_one, one_mul]
  congr 1
  ring

theorem cor_vanishing_error_iff (q : ℕ) (hq : 2 ≤ q)
    (U : ∀ n : ℕ, Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (hU : ∀ n, U n ∈ Matrix.unitaryGroup _ ℂ) :
    Tendsto (fun n : ℕ => averageLeastChoiEntropy (U n) / n) atTop (𝓝 0) ↔
      ∃ (π : ∀ n : ℕ, Equiv.Perm (Fin n)) (M : ℕ → ℕ) (c : ∀ n, Fin (M n) → ℂ)
        (V : ∀ n, Fin (M n) → Fin n → Matrix (Fin q) (Fin q) ℂ),
        (∀ n a b, ‖c n a‖ = ‖c n b‖) ∧
        (∀ n a i, V n a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
        Tendsto (fun n : ℕ => frobeniusNorm (U n - permutationOperator (π n) *
          ∑ a, c n a • productOperator (V n a)) / Real.sqrt (q ^ n)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => Real.logb 2 (1 + M n + ∑ a, ‖c n a‖) / n) atTop (𝓝 0) := by
  have hq0 : 0 < q := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  constructor
  · intro hx
    have hx0 : ∀ n : ℕ, 0 ≤ averageLeastChoiEntropy (U n) / n := fun n =>
      div_nonneg (averageLeastChoiEntropy_nonneg hq0 (hU n)) (Nat.cast_nonneg n)
    obtain ⟨a, had⟩ : ∃ a : ℕ → ℝ, ∀ n : ℕ, a n = averageLeastChoiEntropy (U n) *
        Real.logb 2 (2 + (n : ℝ) / averageLeastChoiEntropy (U n)) / n := ⟨_, fun _ => rfl⟩
    have ha_eq : ∀ n : ℕ, a n = (averageLeastChoiEntropy (U n) / n) *
        Real.logb 2 (2 + (averageLeastChoiEntropy (U n) / n)⁻¹) := fun n => by
      rw [had, mul_div_right_comm, inv_div]
    have ha0 : ∀ n, 0 ≤ a n := fun n => by
      rw [ha_eq]
      exact (mul_logb_two_add_inv_le (hx0 n)).1
    have hg : Tendsto (fun n : ℕ => (2 * (averageLeastChoiEntropy (U n) / n) ^ 2 +
        Real.negMulLog (averageLeastChoiEntropy (U n) / n)) / Real.log 2) atTop (𝓝 0) := by
      have h := (((hx.pow 2).const_mul 2).add
        ((Real.continuous_negMulLog.tendsto 0).comp hx)).div_const (Real.log 2)
      have h0 : (2 * (0 : ℝ) ^ 2 + Real.negMulLog 0) / Real.log 2 = 0 := by simp
      rw [h0] at h
      exact h
    have ha : Tendsto a atTop (𝓝 0) := squeeze_zero ha0 (fun n => by
      rw [ha_eq]
      exact (mul_logb_two_add_inv_le (hx0 n)).2) hg
    obtain ⟨b, hbd⟩ : ∃ b : ℕ → ℝ, ∀ n : ℕ, b n = a n + (1 / ((n : ℝ) + 1)) ^ 4 :=
      ⟨_, fun _ => rfl⟩
    have hy : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hb0 : ∀ n, 0 < b n := fun n => by
      rw [hbd]
      have := ha0 n
      have := pow_pos (hy n) 4
      linarith
    have hab : ∀ n, a n ≤ b n := fun n => by
      rw [hbd]
      have := pow_pos (hy n) 4
      linarith
    have hb : Tendsto b atTop (𝓝 0) := by
      have h := ha.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4)
      rw [zero_pow (by norm_num), add_zero] at h
      exact h.congr fun n => (hbd n).symm
    obtain ⟨s, hsd⟩ : ∃ s : ℕ → ℝ, ∀ n : ℕ, s n = Real.sqrt (Real.sqrt (b n)) :=
      ⟨_, fun _ => rfl⟩
    have hs0 : ∀ n, 0 < s n := fun n => by
      rw [hsd]
      exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hb0 n))
    have hs : Tendsto s atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hb
      rw [Real.sqrt_zero] at h1
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      exact h2.congr fun n => (hsd n).symm
    have hsq : ∀ n, s n ^ 2 = Real.sqrt (b n) := fun n => by
      rw [hsd, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hsy : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ s n := fun n => by
      rw [hsd]
      have h4 : (1 / ((n : ℝ) + 1)) ^ 4 ≤ b n := by
        rw [hbd]
        linarith [ha0 n]
      calc 1 / ((n : ℝ) + 1) = Real.sqrt (Real.sqrt ((1 / ((n : ℝ) + 1)) ^ 4)) := by
            rw [show (1 / ((n : ℝ) + 1)) ^ 4 = ((1 / ((n : ℝ) + 1)) ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity), Real.sqrt_sq (hy n).le]
        _ ≤ Real.sqrt (Real.sqrt (b n)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h4)
    obtain ⟨ε, hεd⟩ : ∃ ε : ℕ → ℝ, ∀ n : ℕ, ε n = min (1 / 2) (s n) := ⟨_, fun _ => rfl⟩
    have hε0 : ∀ n, 0 < ε n := fun n => by
      rw [hεd]
      exact lt_min (by norm_num) (hs0 n)
    have hε1 : ∀ n, ε n < 1 := fun n => by
      rw [hεd]
      exact (min_le_left _ _).trans_lt (by norm_num)
    have hεt : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun n => (hε0 n).le)
      (fun n => by rw [hεd]; exact min_le_right _ _) hs
    choose π hπ using fun n => cor_coefficient_cost_upper q hq n (U n) (hU n)
    choose M c V hMcV using fun n => hπ n (ε n) (hε0 n) (hε1 n)
    refine ⟨π, M, c, V, fun n => (hMcV n).1, fun n => (hMcV n).2.1, ?_, ?_⟩
    · exact squeeze_zero (fun n => div_nonneg (frobeniusNorm_nonneg _) (Real.sqrt_nonneg _))
        (fun n => (hMcV n).2.2.1) hεt
    have hK0 : 0 ≤ 138000000 * (q : ℝ) * Real.logb 2 q :=
      mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two hq1)
    have hD0 : ∀ n : ℕ, 0 ≤ Real.logb 2 (1 + M n + ∑ a, ‖c n a‖) / n := fun n => by
      have h1 := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => norm_nonneg (c n a)
      have h2 := Nat.cast_nonneg (α := ℝ) (M n)
      exact div_nonneg (Real.logb_nonneg one_lt_two (by linarith)) (Nat.cast_nonneg n)
    have hG : Tendsto (fun n : ℕ => 1 / (n : ℝ) + (4 * a n + Real.sqrt (b n)) +
        (1 / (n : ℝ) + Real.log ((n : ℝ) + 1) / n / Real.log 2)) atTop (𝓝 0) := by
      have h := (hinv.add ((ha.const_mul 4).add ((Real.continuous_sqrt.tendsto 0).comp hb))).add
        (hinv.add (tendsto_log_add_one_div.div_const (Real.log 2)))
      have h0 : (0 : ℝ) + (4 * 0 + Real.sqrt 0) + (0 + 0 / Real.log 2) = 0 := by simp
      rw [h0] at h
      exact h
    have hKG := hG.const_mul (138000000 * (q : ℝ) * Real.logb 2 q)
    rw [mul_zero] at hKG
    refine squeeze_zero hD0 (fun n => ?_) hKG
    obtain ⟨-, -, -, hcost⟩ := hMcV n
    have hinvε : 1 / ε n ≤ 2 * ((n : ℝ) + 1) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [hεd]
      rcases le_total (1 / 2) (s n) with h | h
      · rw [min_eq_left h, one_div_one_div]
        linarith
      · rw [min_eq_right h, div_le_iff₀ (hs0 n)]
        have h1 := hsy n
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
    have hlε : Real.logb 2 (1 / ε n) ≤ 1 + Real.log ((n : ℝ) + 1) / Real.log 2 := by
      calc Real.logb 2 (1 / ε n) ≤ Real.logb 2 (2 * ((n : ℝ) + 1)) :=
            Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr (hε0 n)) hinvε
        _ = 1 + Real.log ((n : ℝ) + 1) / Real.log 2 := by
            rw [Real.logb, Real.log_mul (by norm_num) (by positivity), add_div,
              div_self hlog2.ne']
    have hL : Real.logb 2 (1 / ε n) / n ≤
        1 / (n : ℝ) + Real.log ((n : ℝ) + 1) / n / Real.log 2 := by
      calc Real.logb 2 (1 / ε n) / n ≤ (1 + Real.log ((n : ℝ) + 1) / Real.log 2) / n :=
            div_le_div_of_nonneg_right hlε (Nat.cast_nonneg n)
        _ = 1 / (n : ℝ) + Real.log ((n : ℝ) + 1) / n / Real.log 2 := by
            rw [add_div, div_right_comm]
    have haε : a n / ε n ^ 2 ≤ 4 * a n + Real.sqrt (b n) := by
      rw [hεd]
      rcases le_total (1 / 2) (s n) with h | h
      · rw [min_eq_left h]
        have e4 : a n / (1 / 2 : ℝ) ^ 2 = 4 * a n := by ring
        rw [e4]
        linarith [Real.sqrt_nonneg (b n)]
      · rw [min_eq_right h, hsq n]
        have hsb : 0 < Real.sqrt (b n) := Real.sqrt_pos.mpr (hb0 n)
        have h1 : a n / Real.sqrt (b n) ≤ Real.sqrt (b n) := by
          rw [div_le_iff₀ hsb, Real.mul_self_sqrt (hb0 n).le]
          exact hab n
        linarith [ha0 n]
    have hF : (1 + averageLeastChoiEntropy (U n) *
        Real.logb 2 (2 + (n : ℝ) / averageLeastChoiEntropy (U n)) / ε n ^ 2 +
          Real.logb 2 (1 / ε n)) / n ≤ 1 / (n : ℝ) + (4 * a n + Real.sqrt (b n)) +
            (1 / (n : ℝ) + Real.log ((n : ℝ) + 1) / n / Real.log 2) := by
      rw [add_div, add_div, div_right_comm _ (ε n ^ 2), ← had n]
      linarith
    calc Real.logb 2 (1 + M n + ∑ a, ‖c n a‖) / n
        ≤ 138000000 * q * Real.logb 2 q * (1 + averageLeastChoiEntropy (U n) *
          Real.logb 2 (2 + (n : ℝ) / averageLeastChoiEntropy (U n)) / ε n ^ 2 +
            Real.logb 2 (1 / ε n)) / n := div_le_div_of_nonneg_right hcost (Nat.cast_nonneg n)
      _ = 138000000 * q * Real.logb 2 q * ((1 + averageLeastChoiEntropy (U n) *
          Real.logb 2 (2 + (n : ℝ) / averageLeastChoiEntropy (U n)) / ε n ^ 2 +
            Real.logb 2 (1 / ε n)) / n) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hF hK0
  · rintro ⟨π, M, c, V, -, hV, hδ, hD⟩
    have hδ2 : Tendsto (fun n : ℕ => (frobeniusNorm (U n - permutationOperator (π n) *
        ∑ a, c n a • productOperator (V n a)) / Real.sqrt (q ^ n)) ^ 2 *
          (2 * Real.logb 2 q)) atTop (𝓝 0) := by
      have h := (hδ.pow 2).mul_const (2 * Real.logb 2 q)
      rw [zero_pow two_ne_zero, zero_mul] at h
      exact h
    have hR := (hinv.add hD).add hδ2
    rw [add_zero, add_zero] at hR
    refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (averageLeastChoiEntropy_nonneg hq0 (hU n)) (Nat.cast_nonneg n)) ?_ hR
    filter_upwards [hδ.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n h1 hn1
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    obtain ⟨hM, -⟩ := cor_coefficient_sum_ge hq0 (hU n) (π n) (c n) (V n) (hV n) le_rfl h1
    have hconv := cor_coefficient_cost_converse q hq n (U n) (hU n) (π n) (M n) hM (c n) (V n)
    have hMD : Real.logb 2 (M n) ≤ Real.logb 2 (1 + M n + ∑ a, ‖c n a‖) := by
      have h2 := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => norm_nonneg (c n a)
      exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hM) (by linarith)
    rw [div_le_iff₀ hn, add_mul, add_mul, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne']
    nlinarith [hconv, hMD]

open scoped ComplexOrder in
theorem averageLeastChoiEntropy_eq_zero_of_eq {q n : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (π : Equiv.Perm (Fin n)) {c : ℂ}
    (hc : ‖c‖ = 1) {V : Fin n → Matrix (Fin q) (Fin q) ℂ}
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (Fin q) ℂ)
    (hUe : U = permutationOperator π * (c • productOperator V)) :
    averageLeastChoiEntropy U = 0 := by
  have hW : c • productOperator V ∈ Matrix.unitaryGroup _ ℂ :=
    smul_mem_unitaryGroup_of_norm_eq_one hc (productOperator_mem_unitaryGroup hV)
  have hUu : U ∈ Matrix.unitaryGroup _ ℂ := by
    rw [hUe]
    exact Submonoid.mul_mem _ (permutationOperator_mem_unitaryGroup π) hW
  refine le_antisymm ?_ (averageLeastChoiEntropy_nonneg hq hUu)
  unfold averageLeastChoiEntropy
  refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun I _ => ?_) (by positivity)
  refine (ciInf_le (Set.finite_range _).bddBelow (I.map π.toEmbedding)).trans ?_
  rw [hUe, vonNeumannEntropy_choiVector_permutationOperator_mul]
  have hrank := rank_matricization_choiVector_le hq (c • productOperator V) I
    (f := fun p => c * ∏ i, V i (p i).1 (p i).2) (R := 1)
    ((SchmidtRankLE.prod_apply (fun i (p : Fin q × Fin q) => V i p.1 p.2)).const_mul c)
    (fun y x => by simp [productOperator, pairConfiguration])
  have h := vonNeumannEntropy_le_logb_rank
    (ρ := reducedState (D := fun _ => q) (choiVector (c • productOperator V)) (I.disjSum I))
    (posSemidef_reducedState _ _)
    (by rw [trace_reducedState, choiVector_norm hq hW]) (R := 1)
    (by rw [reducedState_eq_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]; exact hrank)
  rwa [Nat.cast_one, Real.logb_one] at h

theorem eq_one_of_productOperator_eq_one {n q : ℕ} (hq : 0 < q)
    {G : Fin n → Matrix (Fin q) (Fin q) ℂ} (hG : productOperator G = 1)
    (htr : ∀ i, (G i).trace = q) (i : Fin n) : G i = 1 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hentry : ∀ y z : Fin n → Fin q, ∏ j, G j (y j) (z j) = if y = z then 1 else 0 :=
    fun y z => by
      have h := congrFun (congrFun hG y) z
      rw [Matrix.one_apply] at h
      exact h
  have hdiag : ∀ (j : Fin n) (a : Fin q), G j a a ≠ 0 := fun j a => by
    have h := hentry (Function.update (fun _ => ⟨0, hq⟩) j a)
      (Function.update (fun _ => ⟨0, hq⟩) j a)
    rw [ite_eq_left rfl] at h
    have h1 : ∏ k, G k (Function.update (fun _ => (⟨0, hq⟩ : Fin q)) j a k)
        (Function.update (fun _ => (⟨0, hq⟩ : Fin q)) j a k) ≠ 0 := by
      rw [h]
      exact one_ne_zero
    have := Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ _)
    rwa [Function.update_self] at this
  have hoff : ∀ a b : Fin q, a ≠ b → G i a b = 0 := fun a b hab => by
    have h := hentry (Function.update (fun _ => ⟨0, hq⟩) i a)
      (Function.update (fun _ => ⟨0, hq⟩) i b)
    have hne : Function.update (fun _ => (⟨0, hq⟩ : Fin q)) i a ≠
        Function.update (fun _ => ⟨0, hq⟩) i b := fun h' => hab (by simpa using congrFun h' i)
    rw [ite_eq_right hne] at h
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h
    by_cases hji : j = i
    · subst hji
      simpa using hj
    · rw [Function.update_of_ne hji, Function.update_of_ne hji] at hj
      exact absurd hj (hdiag j _)
  have hconst : ∀ a b : Fin q, G i a a = G i b b := fun a b => by
    have ha := hentry (Function.update (fun _ => ⟨0, hq⟩) i a)
      (Function.update (fun _ => ⟨0, hq⟩) i a)
    have hb := hentry (Function.update (fun _ => ⟨0, hq⟩) i b)
      (Function.update (fun _ => ⟨0, hq⟩) i b)
    rw [ite_eq_left rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self] at ha
    rw [ite_eq_left rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self] at hb
    have hrest : ∏ j ∈ Finset.univ.erase i,
        G j (Function.update (fun _ => (⟨0, hq⟩ : Fin q)) i a j)
          (Function.update (fun _ => (⟨0, hq⟩ : Fin q)) i a j) =
        ∏ j ∈ Finset.univ.erase i, G j (Function.update (fun _ => (⟨0, hq⟩ : Fin q)) i b j)
          (Function.update (fun _ => (⟨0, hq⟩ : Fin q)) i b j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
          Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest] at ha
    have hP : ∏ j ∈ Finset.univ.erase i, G j (Function.update (fun _ => (⟨0, hq⟩ : Fin q)) i b j)
        (Function.update (fun _ => (⟨0, hq⟩ : Fin q)) i b j) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hb
      exact zero_ne_one hb
    exact mul_right_cancel₀ hP (ha.trans hb.symm)
  have hg : ∀ a, G i a a = 1 := fun a => by
    have h2 : ∑ b : Fin q, G i b b = q := htr i
    have hs : ∑ b : Fin q, G i b b = q * G i a a := by
      rw [Finset.sum_congr rfl fun b _ => hconst b a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hs] at h2
    exact mul_left_cancel₀ hq' (h2.trans (mul_one _).symm)
  ext a b
  rw [Matrix.one_apply]
  split_ifs with hab
  · subst hab
    exact hg a
  · exact hoff a b hab

theorem trace_productOperator {n q : ℕ} (G : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (productOperator G).trace = ∏ i, (G i).trace := by
  simp only [Matrix.trace, Matrix.diag, productOperator]
  exact (Fintype.prod_sum fun i a => G i a a).symm

theorem trace_mul_conjTranspose_eq {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) :
    (A * Aᴴ).trace = ((∑ y, ∑ z, ‖A y z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.conjTranspose_apply]
  exact Complex.mul_conj' _

theorem exists_eq_of_averageLeastChoiEntropy_eq_zero {q n : ℕ} (hq : 2 ≤ q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (he : averageLeastChoiEntropy U = 0) :
    ∃ (π : Equiv.Perm (Fin n)) (c : ℂ) (V : Fin n → Matrix (Fin q) (Fin q) ℂ),
      ‖c‖ = 1 ∧ (∀ i, V i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
      U = permutationOperator π * (c • productOperator V) := by
  have hq0 : 0 < q := by omega
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, U default default, fun i => i.elim0, ?_, fun i => i.elim0, ?_⟩
    · have h := B0077.frobeniusNorm_sq_of_mem_unitaryGroup hU
      rw [frobeniusNorm_sq, Fintype.sum_unique, Fintype.sum_unique, Fintype.card_unique,
        Nat.cast_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · ext y z
      rw [Subsingleton.elim y default, Subsingleton.elim z default]
      simp [Matrix.mul_apply, permutationOperator, productOperator]
  obtain ⟨σ, U', H, W, hU', hσU, hH0, hHle, hWn, -, hL⟩ := exists_productOperator_expansion hq hn hU
  have hqq : 2 ≤ q * q := by nlinarith
  have hH : H = 0 := by
    simp only [he, mul_zero, zero_div] at hHle
    rw [truncatedQaryEntropy_zero hqq, mul_zero] at hHle
    linarith
  obtain ⟨L, -, hLc, hLe⟩ := hL (Real.log (3 / 2)) (Real.log_pos (by norm_num))
  rw [hH, zero_div, Real.sqrt_zero] at hLe
  have hsq : 0 < Real.sqrt ((q : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hz := le_antisymm hLe (div_nonneg (frobeniusNorm_nonneg _) (Real.sqrt_nonneg _))
  rw [div_eq_zero_iff, or_iff_left hsq.ne', frobeniusNorm_eq_norm, norm_eq_zero,
    sub_eq_zero] at hz
  have hc1 : L.card ≤ 1 := by
    rw [Real.exp_log (by norm_num)] at hLc
    by_contra h
    have h2 : (2 : ℝ) ≤ L.card := by exact_mod_cast (by omega : 2 ≤ L.card)
    linarith
  have hL0 : L ≠ ∅ := by
    intro hL0
    rw [hL0, Finset.sum_empty] at hz
    have hcard : (0 : ℝ) < Fintype.card (Fin n → Fin q) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      positivity
    have h := B0077.frobeniusNorm_sq_of_mem_unitaryGroup hU'
    have h0 : (Fintype.card (Fin n → Fin q) : ℝ) = 0 := by
      rw [← h, hz, frobeniusNorm_eq_norm, norm_zero]
      norm_num
    linarith
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp
    (le_antisymm hc1 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hL0)))
  rw [Finset.sum_singleton] at hz
  generalize ho : (∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n = o at hz
  have hu := Matrix.mem_unitaryGroup_iff.mp hU'
  rw [hz, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.star_eq_conjTranspose,
    conjTranspose_productOperator, productOperator_mul] at hu
  have htrG : ∀ i, (W x i * (W x i)ᴴ).trace = q := fun i => by
    rw [trace_mul_conjTranspose_eq, hWn x i, Complex.ofReal_natCast]
  have htr := congrArg Matrix.trace hu
  rw [Matrix.trace_smul, trace_productOperator, Matrix.trace_one, smul_eq_mul] at htr
  simp only [htrG, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow] at htr
  have hoo : o * star o = 1 :=
    mul_right_cancel₀ (pow_ne_zero n hq') (htr.trans (one_mul _).symm)
  rw [hoo, one_smul] at hu
  refine ⟨σ, o, W x, ?_, fun i => ?_, ?_⟩
  · have h1 : (‖o‖ : ℂ) ^ 2 = 1 := by
      rw [← Complex.mul_conj']
      exact hoo
    have h2 : ‖o‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact eq_one_of_productOperator_eq_one hq0 hu htrG i
  · rw [← hσU, hz]

theorem cor_zero_entropy_iff (q : ℕ) (hq : 2 ≤ q) (n : ℕ)
    (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    averageLeastChoiEntropy U = 0 ↔
      ∃ (π : Equiv.Perm (Fin n)) (c : ℂ) (V : Fin n → Matrix (Fin q) (Fin q) ℂ),
        ‖c‖ = 1 ∧ (∀ i, V i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
        U = permutationOperator π * (c • productOperator V) := by
  refine ⟨exists_eq_of_averageLeastChoiEntropy_eq_zero hq hU, ?_⟩
  rintro ⟨π, c, V, hc, hV, hUe⟩
  exact averageLeastChoiEntropy_eq_zero_of_eq (by omega) π hc hV hUe

theorem cor_zero_entropy_cost (q : ℕ) (hq : 2 ≤ q) (n : ℕ)
    (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (he : averageLeastChoiEntropy U = 0) :
    ∃ (π : Equiv.Perm (Fin n)) (c : Fin 1 → ℂ) (V : Fin 1 → Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ a b, ‖c a‖ = ‖c b‖) ∧ (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
      frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) = 0 ∧
      Real.logb 2 (1 + ((1 : ℕ) : ℝ) + ∑ a, ‖c a‖) = Real.logb 2 3 := by
  obtain ⟨π, c, V, hc, hV, hUe⟩ := exists_eq_of_averageLeastChoiEntropy_eq_zero hq hU he
  refine ⟨π, fun _ => c, fun _ => V, fun _ _ => rfl, fun _ i => hV i, ?_, ?_⟩
  · simp only [Fin.sum_univ_one]
    rw [← hUe, sub_self, frobeniusNorm_eq_norm, norm_zero]
  · simp only [Fin.sum_univ_one]
    rw [hc]
    norm_num

end P0019Cost
