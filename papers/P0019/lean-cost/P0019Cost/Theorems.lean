module

public import B0150

@[expose] public section

namespace P0019Cost

open B0077 B0150 Matrix

theorem thm_entropy_coefficient_cost : B0150.Statements.CoefficientCost := B0150.R0365

theorem thm_fixed_bases : B0150.Statements.FixedLocalBasesEntropy := B0150.R0366

theorem cor_coefficient_cost_upper : ∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∃ π : Equiv.Perm (Fin n), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (M : ℕ) (c : Fin M → ℂ)
          (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          (∀ a b, ‖c a‖ = ‖c b‖) ∧
          (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n) ≤ ε ∧
          Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤
            138000000 * q * Real.logb 2 q * (1 + averageLeastChoiEntropy U *
              Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 +
                Real.logb 2 (1 / ε)) := by
  obtain ⟨h, -⟩ := B0150.R0365
  exact h

theorem cor_coefficient_cost_converse : ∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∀ (π : Equiv.Perm (Fin n)) (M : ℕ), 0 < M →
        ∀ (c : Fin M → ℂ) (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          averageLeastChoiEntropy U ≤ 1 + Real.logb 2 M +
            (frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q) := by
  obtain ⟨-, h, -⟩ := B0150.R0365
  exact h

theorem cor_cost_family_witness (r : ℕ) (hr : 2 ≤ r) :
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
          (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) ≤ ∑ j, ‖c j‖ := by
  obtain ⟨-, -, h, -⟩ := B0150.R0365
  exact (h r hr).1

theorem cor_cost_family_upper (r : ℕ) (hr : 2 ≤ r) :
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
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r := by
  obtain ⟨-, -, h, -⟩ := B0150.R0365
  exact (h r hr).2

theorem cor_cost_family_matching (r : ℕ) (hr : 2 ≤ r) :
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
          (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) ≤ ∑ j, ‖c j‖) ∧
      ∃ (π : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧
        (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r := by
  obtain ⟨U, hU, hA, hL⟩ := cor_cost_family_witness r hr
  exact ⟨U, hU, hA, hL, cor_cost_family_upper r hr U hU hA⟩

theorem cor_cost_family_sharp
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
      ∃ (π : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧
        (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  obtain ⟨U, hU, hA, hL, hup⟩ := cor_cost_family_matching r hr2
  refine ⟨U, hU, hA, fun m π c V hV he => ?_, hup⟩
  have h1 := (hasym r hr).trans (hL m π c V hV he)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 / 32 * r * Real.logb 2 r) := by positivity
  have hs : 0 < ∑ j, ‖c j‖ := hpos.trans_le h1
  have h2 : 1 / 32 * r * Real.logb 2 r ≤ Real.logb 2 (∑ j, ‖c j‖) := by
    have := Real.logb_le_logb_of_le one_lt_two hpos h1
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  refine ⟨h2, h2.trans (Real.logb_le_logb_of_le one_lt_two hs ?_)⟩
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem cor_no_linear_cost : ¬ ∃ K : ℝ,
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
    ∃ (π : Equiv.Perm (Fin n)) (M : ℕ) (c : Fin M → ℂ)
      (V : Fin M → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
          Real.sqrt (2 ^ n) ≤ 1 / 3 ∧
      Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ K * (1 + averageLeastChoiEntropy U) := by
  obtain ⟨-, -, -, h⟩ := B0150.R0365
  exact h

theorem cor_fixed_accuracy_cost : ∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∃ π : Equiv.Perm (Fin n), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (M : ℕ) (c : Fin M → ℂ)
          (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          (∀ a b, ‖c a‖ = ‖c b‖) ∧
          (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n) ≤ ε ∧
          Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤
            138000000 * q * Real.logb 2 q * (1 + 1 / ε ^ 2 + Real.logb 2 (1 / ε)) *
              (1 + averageLeastChoiEntropy U *
                Real.logb 2 (2 + n / averageLeastChoiEntropy U)) := by
  intro q hq n U hU
  obtain ⟨π, hπ⟩ := cor_coefficient_cost_upper q hq n U hU
  refine ⟨π, fun ε h0 h1 => ?_⟩
  obtain ⟨M, c, V, h1', h2', h3', h4'⟩ := hπ ε h0 h1
  refine ⟨M, c, V, h1', h2', h3', h4'.trans ?_⟩
  have he : 0 ≤ averageLeastChoiEntropy U := averageLeastChoiEntropy_nonneg (by omega) hU
  have hd : 0 ≤ (n : ℝ) / averageLeastChoiEntropy U := div_nonneg (Nat.cast_nonneg n) he
  have hL : 0 ≤ averageLeastChoiEntropy U * Real.logb 2 (2 + n / averageLeastChoiEntropy U) :=
    mul_nonneg he (Real.logb_nonneg one_lt_two (by linarith))
  have hl : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ h0]; linarith)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hK : 0 ≤ (138000000 : ℝ) * q * Real.logb 2 q :=
    mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two hq1)
  have hinv : 0 ≤ 1 / ε ^ 2 := by positivity
  rw [mul_assoc _ (1 + 1 / ε ^ 2 + _)]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have e : averageLeastChoiEntropy U * Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 =
      averageLeastChoiEntropy U * Real.logb 2 (2 + n / averageLeastChoiEntropy U) *
        (1 / ε ^ 2) := by ring
  rw [e]
  nlinarith [mul_nonneg hl hL]

theorem cor_fixed_bases_state (n : ℕ) :
    star (controlledHadamardState n) ⬝ᵥ controlledHadamardState n = 1 ∧
    ∀ A : Finset (Fin (n + 1)),
      vonNeumannEntropy (reducedState (D := fun _ => 2) (controlledHadamardState n) A) ≤ 1 :=
  ⟨(B0150.R0366 n).1, (B0150.R0366 n).2.1⟩

theorem cor_fixed_bases_conditional (n : ℕ) :
    (∀ x y, star (productVector (D := fun _ => 2) (controlledHadamardBasis n x)) ⬝ᵥ
      productVector (D := fun _ => 2) (controlledHadamardBasis n y) = if x = y then 1 else 0) ∧
    (∀ x, ‖star (productVector (D := fun _ => 2) (controlledHadamardBasis n x)) ⬝ᵥ
      controlledHadamardState n‖ ^ 2 = if ∀ j : Fin n, x j.succ = 0 then 2⁻¹ else 0) ∧
    shannonEntropy (fun x => ‖star (productVector (D := fun _ => 2)
      (controlledHadamardBasis n x)) ⬝ᵥ controlledHadamardState n‖ ^ 2) = 1 :=
  (B0150.R0366 n).2.2.1

theorem cor_fixed_bases_lower (n : ℕ) (b : Fin (n + 1) → Fin 2 → Fin 2 → ℂ)
    (hb : ∀ i k l, star (b i k) ⬝ᵥ b i l = if k = l then 1 else 0) :
    (n : ℝ) / 2 ≤ shannonEntropy (fun x : Fin (n + 1) → Fin 2 =>
      ‖star (productVector (D := fun _ => 2) (fun i => b i (x i))) ⬝ᵥ
        controlledHadamardState n‖ ^ 2) :=
  (B0150.R0366 n).2.2.2 b hb

theorem cor_fixed_bases_adaptive (n : ℕ) :
    (∀ (x y : Fin (n + 1) → Fin 2) (i : Fin (n + 1)), (∀ j, j ≤ i → x j = y j) →
      controlledHadamardBasis n x i = controlledHadamardBasis n y i) ∧
    ∀ (x : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) (a b : Fin 2),
      star (controlledHadamardBasis n (Function.update x i a) i) ⬝ᵥ
        controlledHadamardBasis n (Function.update x i b) i = if a = b then 1 else 0 := by
  refine ⟨fun x y i h => ?_, fun x i a b => ?_⟩
  · have h0 : x 0 = y 0 := h 0 (Fin.zero_le i)
    have hi : x i = y i := h i le_rfl
    simp only [controlledHadamardBasis, h0, hi]
  · by_cases hi : i = 0
    · subst hi
      simp only [controlledHadamardBasis, true_or, ↓reduceIte, Function.update_self]
      exact star_single_dotProduct_single a b
    · simp only [controlledHadamardBasis, hi, false_or, Function.update_self,
        Function.update_of_ne (Ne.symm hi)]
      by_cases h0 : x 0 = 0
      · simp only [h0, ↓reduceIte]
        exact star_single_dotProduct_single a b
      · simp only [h0, ↓reduceIte]
        exact star_hadamardVector_dotProduct a b

theorem cor_fixed_bases_average (n : ℕ) :
    averageEntanglementEntropy (D := fun _ => 2) (controlledHadamardState n) ≤ 1 := by
  rw [averageEntanglementEntropy, div_le_iff₀ (by positivity)]
  calc ∑ A : Finset (Fin (n + 1)),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (controlledHadamardState n) A) ≤
          ∑ _A : Finset (Fin (n + 1)), (1 : ℝ) :=
        Finset.sum_le_sum fun A _ => vonNeumannEntropy_reducedState_controlledHadamardState_le n A
    _ = 1 * 2 ^ Fintype.card (Fin (n + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast
        ring

theorem cor_fixed_bases_gap (n : ℕ) (b : Fin (n + 1) → Fin 2 → Fin 2 → ℂ)
    (hb : ∀ i k l, star (b i k) ⬝ᵥ b i l = if k = l then 1 else 0) :
    (n : ℝ) / 2 - 1 ≤ shannonEntropy (fun x : Fin (n + 1) → Fin 2 =>
      ‖star (productVector (D := fun _ => 2) (fun i => b i (x i))) ⬝ᵥ
        controlledHadamardState n‖ ^ 2) -
      shannonEntropy (fun x => ‖star (productVector (D := fun _ => 2)
        (controlledHadamardBasis n x)) ⬝ᵥ controlledHadamardState n‖ ^ 2) := by
  have h1 := shannonEntropy_controlledHadamardBasis n
  have h2 := cor_fixed_bases_lower n b hb
  linarith

theorem cor_fixed_bases_strict (n : ℕ) (hn : 3 ≤ n) (b : Fin (n + 1) → Fin 2 → Fin 2 → ℂ)
    (hb : ∀ i k l, star (b i k) ⬝ᵥ b i l = if k = l then 1 else 0) :
    shannonEntropy (fun x => ‖star (productVector (D := fun _ => 2)
        (controlledHadamardBasis n x)) ⬝ᵥ controlledHadamardState n‖ ^ 2) <
      shannonEntropy (fun x : Fin (n + 1) → Fin 2 =>
        ‖star (productVector (D := fun _ => 2) (fun i => b i (x i))) ⬝ᵥ
          controlledHadamardState n‖ ^ 2) := by
  have h1 := shannonEntropy_controlledHadamardBasis n
  have h2 := cor_fixed_bases_lower n b hb
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem cor_fixed_bases_computational (n : ℕ) :
    shannonEntropy (fun x : Fin (n + 1) → Fin 2 => ‖controlledHadamardState n x‖ ^ 2) =
      1 + n / 2 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have h2n : ‖((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (by positivity)]
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have c0 : ∀ y : Fin n → Fin 2, (Fin.cons (0 : Fin 2) y : Fin (n + 1) → Fin 2) = 0 ↔ y = 0 := by
    intro y
    constructor
    · intro h
      funext j
      simpa using congrFun h j.succ
    · rintro rfl
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have c1 : ∀ y : Fin n → Fin 2, (Fin.cons (1 : Fin 2) y : Fin (n + 1) → Fin 2) ≠ 0 := by
    intro y h
    simpa using congrFun h 0
  have e : ∀ (b : Fin 2) (y : Fin n → Fin 2),
      Real.negMulLog (‖controlledHadamardState n (Fin.consEquiv (fun _ => Fin 2) (b, y))‖ ^ 2) =
        if b = 0 then (if y = 0 then Real.negMulLog 2⁻¹ else 0)
        else Real.negMulLog (((2 : ℝ) ^ n * 2)⁻¹) := by
    refine Fin.forall_fin_two.mpr ⟨fun y => ?_, fun y => ?_⟩
    · change Real.negMulLog (‖controlledHadamardState n (Fin.cons (0 : Fin 2) y)‖ ^ 2) = _
      by_cases hy : y = 0
      · subst hy
        simp only [controlledHadamardState, (c0 0).mpr rfl, Pi.zero_apply, h01,
          ↓reduceIte, add_zero, one_div, norm_inv_sqrt_two_sq]
      · have hc : ¬ (Fin.cons (0 : Fin 2) y : Fin (n + 1) → Fin 2) = 0 := mt (c0 y).mp hy
        simp [controlledHadamardState, hc, h01, hy]
    · change Real.negMulLog (‖controlledHadamardState n (Fin.cons (1 : Fin 2) y)‖ ^ 2) = _
      simp only [controlledHadamardState, c1 y, Fin.cons_zero, h10, ↓reduceIte, zero_add]
      rw [norm_div, div_pow, h2n, h2]
      congr 1
      ring
  unfold shannonEntropy
  rw [← Finset.sum_div, div_eq_iff hl, ← (Fin.consEquiv fun _ => Fin 2).sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [e, h10, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  simp only [Real.negMulLog, Real.log_inv,
    Real.log_mul (pow_ne_zero n two_ne_zero) two_ne_zero, Real.log_pow]
  field_simp
  ring

end P0019Cost
