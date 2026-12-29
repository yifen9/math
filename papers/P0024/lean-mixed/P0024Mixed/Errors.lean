module

public import P0024Mixed.Corollaries

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements

universe u

theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [pow_succ]
    have h1 : 0 < 2 ^ n := by positivity
    generalize 2 ^ n = t at ih h1 ⊢
    omega

theorem two_pow_nonMonomialCount_le {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i) (hA : ∀ i, IsUnit (A i)) :
    2 ^ nonMonomialCount A ≤ ∏ i, d i := by
  classical
  calc 2 ^ nonMonomialCount A = ∏ i, (if IsMonomial (A i) then 1 else 2) := by
        rw [Finset.prod_ite, prod_const_one, one_mul, prod_const, nonMonomialCount,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ ∏ i, d i := by
        refine Finset.prod_le_prod fun i _ => ?_
        split_ifs with h
        · exact hd i
        · exact B0061.two_le_of_not_isMonomial (hA i) h

theorem floor_mul_le_self {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) : ⌊a * (n : ℝ)⌋₊ ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) ha1)

theorem bernoulliAvg_nonneg {n : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {f : Finset (Fin n) → Finset (Fin n) → ℝ} (h : ∀ I J, 0 ≤ f I J) :
    0 ≤ bernoulliAvg a b f :=
  (bernoulliAvg_zero a b).symm.le.trans (B0061.bernoulliAvg_mono ha0 ha1 hb0 hb1 h)

theorem bernoulliAvg_card_left {n : ℕ} (a b : ℝ) :
    bernoulliAvg a b (fun I _ => ((I : Finset (Fin n)).card : ℝ)) = a * n := by
  rw [B0061.bernoulliAvg_eq_bern]
  simp only [B0061.bern_const]
  rw [B0061.bern_card, Finset.card_univ, Fintype.card_fin]

theorem bernoulliAvg_card_right {n : ℕ} (a b : ℝ) :
    bernoulliAvg a b (fun _ J => ((J : Finset (Fin n)).card : ℝ)) = b * n := by
  rw [B0061.bernoulliAvg_eq_bern]
  simp only [B0061.bern_card, Finset.card_univ, Fintype.card_fin, B0061.bern_const]

theorem bernoulliAvg_sub_div {n : ℕ} (a b N : ℝ) (f g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => (f I J - g I J) / N) =
      bernoulliAvg a b f / N - bernoulliAvg a b g / N := by
  have h : (fun I J => (f I J - g I J) / N) = fun I J => 1 / N * f I J + -1 / N * g I J := by
    funext I J
    ring
  rw [h, B0157.bernoulliAvg_add, B0157.bernoulliAvg_const_mul, B0157.bernoulliAvg_const_mul]
  ring

theorem abs_uniformAvg_sub_le {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
    (φ : Finset (Fin n) → Finset (Fin n) → ℝ) (z : ℝ) :
    |uniformAvg p q φ - z| ≤ uniformAvg p q (fun I J => |φ I J - z|) := by
  have h1 : uniformAvg p q (fun I J => -z + 1 * φ I J) ≤
      uniformAvg p q (fun I J => |φ I J - z|) :=
    B0061.uniformAvg_le_of_le fun I _ J _ => by
      rw [show -z + 1 * φ I J = φ I J - z by ring]
      exact le_abs_self _
  have h2 : uniformAvg p q (fun I J => z + -1 * φ I J) ≤
      uniformAvg p q (fun I J => |φ I J - z|) :=
    B0061.uniformAvg_le_of_le fun I _ J _ => by
      rw [show z + -1 * φ I J = -(φ I J - z) by ring]
      exact neg_le_abs _
  rw [B0061.uniformAvg_affine hp hq] at h1
  rw [B0061.uniformAvg_affine hp hq] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cor_mixed_prob_bern (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    bernoulliAvg a b (fun I J => if τ ≤ |(subRank (kronProd A) I J : ℝ) /
        ((∏ i, d i : ℕ) : ℝ) - min a b| then (1 : ℝ) else 0) ≤
      (6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) + c +
        1 / (4 * ((∏ i, d i : ℕ) : ℝ) * c)) / τ := by
  have hτ' : 0 ≤ 1 / τ := div_nonneg zero_le_one hτ.le
  have hpt : ∀ I J : Finset (Fin (∏ i, d i)), (if τ ≤ |(subRank (kronProd A) I J : ℝ) /
      ((∏ i, d i : ℕ) : ℝ) - min a b| then (1 : ℝ) else 0) ≤
      1 / τ * |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b| := by
    intro I J
    split_ifs with h
    · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hτ, one_mul]
      exact h
    · exact mul_nonneg hτ' (abs_nonneg _)
  calc _ ≤ bernoulliAvg a b (fun I J => 1 / τ *
        |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|) :=
        B0061.bernoulliAvg_mono ha0 ha1 hb0 hb1 hpt
    _ = 1 / τ * bernoulliAvg a b (fun I J =>
        |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|) :=
        B0157.bernoulliAvg_const_mul a b (1 / τ) _
    _ ≤ 1 / τ * (6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
          Real.sqrt (Real.log (2 + nonMonomialCount A)) + c +
        1 / (4 * ((∏ i, d i : ℕ) : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left (cor_mixed_abs_bern D A hd hA ha0 ha1 hb0 hb1 hc) hτ'
    _ = _ := by ring

theorem cor_mixed_prob_uniform (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {e τ : ℝ} (he : 0 < e) (hτ : 0 < τ) :
    uniformAvg ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊
        (fun I J => if τ ≤ |(subRank (kronProd A) I J : ℝ) /
          ((∏ i, d i : ℕ) : ℝ) - min a b| then (1 : ℝ) else 0) ≤
      (e + 6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) +
        1 / (2 * e ^ 2 * ((∏ i, d i : ℕ) : ℝ)) + 1 / ((∏ i, d i : ℕ) : ℝ)) / τ := by
  have hτ' : 0 ≤ 1 / τ := div_nonneg zero_le_one hτ.le
  have hpt : ∀ I J : Finset (Fin (∏ i, d i)), (if τ ≤ |(subRank (kronProd A) I J : ℝ) /
      ((∏ i, d i : ℕ) : ℝ) - min a b| then (1 : ℝ) else 0) ≤
      0 + 1 / τ * |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b| := by
    intro I J
    rw [zero_add]
    split_ifs with h
    · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hτ, one_mul]
      exact h
    · exact mul_nonneg hτ' (abs_nonneg _)
  have h1 := B0061.uniformAvg_le_of_le
    (p := ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊) (q := ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊)
    fun I _ J _ => hpt I J
  rw [B0061.uniformAvg_affine (floor_mul_le_self ha1 _) (floor_mul_le_self hb1 _),
    zero_add] at h1
  refine h1.trans ?_
  calc 1 / τ * uniformAvg ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊
        (fun I J => |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|)
      ≤ 1 / τ * (e + 6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
          Real.sqrt (Real.log (2 + nonMonomialCount A)) +
          1 / (2 * e ^ 2 * ((∏ i, d i : ℕ) : ℝ)) + 1 / ((∏ i, d i : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (cor_mixed_abs_uniform D A hd hA ha0 ha1 hb0 hb1 he) hτ'
    _ = _ := by ring

theorem cor_mixed_deficiency (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ bernoulliAvg a b (fun I J =>
        (min (I.card : ℝ) J.card - subRank (kronProd A) I J) / ((∏ i, d i : ℕ) : ℝ)) ∧
      bernoulliAvg a b (fun I J =>
          (min (I.card : ℝ) J.card - subRank (kronProd A) I J) / ((∏ i, d i : ℕ) : ℝ)) ≤
        6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) := by
  have hNpos : (0 : ℝ) < ((∏ i, d i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (hd i).1)
  have hr : ∀ I J : Finset (Fin (∏ i, d i)),
      (subRank (kronProd A) I J : ℝ) ≤ min (I.card : ℝ) J.card := fun I J =>
    le_min (by exact_mod_cast B0061.subRank_le_card_left (kronProd A) I J)
      (by exact_mod_cast B0061.subRank_le_card_right (kronProd A) I J)
  refine ⟨bernoulliAvg_nonneg ha0 ha1 hb0 hb1 fun I J =>
    div_nonneg (sub_nonneg.mpr (hr I J)) hNpos.le, ?_⟩
  have h1 : bernoulliAvg a b (fun I J =>
      (min (I.card : ℝ) J.card - subRank (kronProd A) I J) / ((∏ i, d i : ℕ) : ℝ)) ≤
      a - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) := by
    calc _ ≤ bernoulliAvg a b (fun I J =>
          ((I.card : ℝ) - subRank (kronProd A) I J) / ((∏ i, d i : ℕ) : ℝ)) :=
          B0061.bernoulliAvg_mono ha0 ha1 hb0 hb1 fun I J =>
            div_le_div_of_nonneg_right (by linarith [min_le_left (I.card : ℝ) J.card])
              hNpos.le
      _ = _ := by
          rw [bernoulliAvg_sub_div, bernoulliAvg_card_left, mul_div_assoc,
            div_self hNpos.ne', mul_one]
  have h2 : bernoulliAvg a b (fun I J =>
      (min (I.card : ℝ) J.card - subRank (kronProd A) I J) / ((∏ i, d i : ℕ) : ℝ)) ≤
      b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) := by
    calc _ ≤ bernoulliAvg a b (fun I J =>
          ((J.card : ℝ) - subRank (kronProd A) I J) / ((∏ i, d i : ℕ) : ℝ)) :=
          B0061.bernoulliAvg_mono ha0 ha1 hb0 hb1 fun I J =>
            div_le_div_of_nonneg_right (by linarith [min_le_right (I.card : ℝ) J.card])
              hNpos.le
      _ = _ := by
          rw [bernoulliAvg_sub_div, bernoulliAvg_card_right, mul_div_assoc,
            div_self hNpos.ne', mul_one]
  have h3 := (thm_mixed_rank_upper D K k d A hd hA a b ha0 ha1 hb0 hb1).2
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at h3
    linarith
  · rw [min_eq_right hba] at h3
    linarith

theorem cor_mixed_bias_uniform (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {e : ℝ} (he : 0 < e) :
    |uniformAvg ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊
        (fun I J => (subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ)) - min a b| ≤
      e + 6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) +
        1 / (2 * e ^ 2 * ((∏ i, d i : ℕ) : ℝ)) + 1 / ((∏ i, d i : ℕ) : ℝ) :=
  (abs_uniformAvg_sub_le (floor_mul_le_self ha1 _) (floor_mul_le_self hb1 _) _ _).trans
    (cor_mixed_abs_uniform D A hd hA ha0 ha1 hb0 hb1 he)

theorem cor_mixed_errors_vanish (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] (k : ℕ) (d : Fin k → ℕ)
      (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K),
      (∀ i, 1 ≤ d i ∧ d i ≤ D) → (∀ i, IsUnit (A i)) → m₀ ≤ nonMonomialCount A →
      ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        bernoulliAvg a b (fun I J =>
            |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|) ≤ ε ∧
          uniformAvg ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊ (fun I J =>
            |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|) ≤ ε := by
  refine ⟨max ⌈Real.exp ((6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / (ε / 4)) ^ 2)⌉₊
    ⌈9 / (4 * ε ^ 2) + 32 / ε ^ 3 + 4 / ε⌉₊, ?_⟩
  intro K _ k d A hd hA hm a b ha0 ha1 hb0 hb1
  have hU : 6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
      Real.sqrt (Real.log (2 + nonMonomialCount A)) ≤ ε / 4 :=
    B0157.rate_le_of_le (by positivity) (by linarith) ((le_max_left _ _).trans hm)
  have hT : 9 / (4 * ε ^ 2) + 32 / ε ^ 3 + 4 / ε ≤ ((∏ i, d i : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (9 / (4 * ε ^ 2) + 32 / ε ^ 3 + 4 / ε)
    have h2 : ⌈9 / (4 * ε ^ 2) + 32 / ε ^ 3 + 4 / ε⌉₊ ≤ ∏ i, d i :=
      (le_max_right _ _).trans (hm.trans ((le_two_pow _).trans
        (two_pow_nonMonomialCount_le A (fun i => (hd i).1) hA)))
    have h3 : ((⌈9 / (4 * ε ^ 2) + 32 / ε ^ 3 + 4 / ε⌉₊ : ℕ) : ℝ) ≤
        ((∏ i, d i : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hq1 : 0 < 9 / (4 * ε ^ 2) := by positivity
  have hq2 : 0 < 32 / ε ^ 3 := by positivity
  have hq3 : 0 < 4 / ε := by positivity
  have hNpos : (0 : ℝ) < ((∏ i, d i : ℕ) : ℝ) := by linarith
  have h9 : 9 ≤ ((∏ i, d i : ℕ) : ℝ) * (4 * ε ^ 2) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  have h32 : 32 ≤ ((∏ i, d i : ℕ) : ℝ) * ε ^ 3 := (div_le_iff₀ (by positivity)).mp (by linarith)
  have h4 : 4 ≤ ((∏ i, d i : ℕ) : ℝ) * ε := (div_le_iff₀ hε).mp (by linarith)
  constructor
  · have h := cor_mixed_abs_bern D A hd hA ha0 ha1 hb0 hb1 (c := ε / 3) (by positivity)
    have hc : 1 / (4 * ((∏ i, d i : ℕ) : ℝ) * (ε / 3)) ≤ ε / 3 := by
      rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hNpos) (by positivity))]
      nlinarith
    linarith
  · have h := cor_mixed_abs_uniform D A hd hA ha0 ha1 hb0 hb1 (e := ε / 4) (by positivity)
    have hc1 : 1 / (2 * (ε / 4) ^ 2 * ((∏ i, d i : ℕ) : ℝ)) ≤ ε / 4 := by
      rw [div_le_iff₀ (mul_pos (by positivity) hNpos)]
      nlinarith
    have hc2 : 1 / ((∏ i, d i : ℕ) : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hNpos]
      nlinarith
    linarith

theorem cor_mixed_abs_limit (D : ℕ) (L : ℕ → Type u) [∀ n, Field (L n)] (k : ℕ → ℕ)
    (d : ∀ n, Fin (k n) → ℕ) (A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n))
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D) (hA : ∀ n i, IsUnit (A n i)) :
    ((∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        bernoulliAvg a b (fun I J => |(subRank (kronProd (A n)) I J : ℝ) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b|) ≤ ε) ↔
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop) ∧
    ((∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        Tendsto (fun n => bernoulliAvg a b (fun I J => |(subRank (kronProd (A n)) I J : ℝ) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b|)) atTop (𝓝 0)) ↔
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop) := by
  have hMU : Tendsto (fun n => nonMonomialCount (A n)) atTop atTop →
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        bernoulliAvg a b (fun I J => |(subRank (kronProd (A n)) I J : ℝ) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b|) ≤ ε := by
    intro hM ε hε
    obtain ⟨m₀, hm₀⟩ := cor_mixed_errors_vanish.{u} D hε
    obtain ⟨n₀, hn₀⟩ := (tendsto_atTop_atTop.mp hM) m₀
    exact ⟨n₀, fun n hn a b ha0 ha1 hb0 hb1 =>
      (hm₀ (L n) (k n) (d n) (A n) (hd n) (hA n) (hn₀ n hn) a b ha0 ha1 hb0 hb1).1⟩
  have hUP : (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b →
      b ≤ 1 → bernoulliAvg a b (fun I J => |(subRank (kronProd (A n)) I J : ℝ) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b|) ≤ ε) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        Tendsto (fun n => bernoulliAvg a b (fun I J => |(subRank (kronProd (A n)) I J : ℝ) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b|)) atTop (𝓝 0) := by
    intro hU a b ha0 ha1 hb0 hb1
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hU (ε / 2) (by linarith)
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (bernoulliAvg_nonneg ha0 ha1 hb0 hb1
      fun I J => abs_nonneg _)]
    exact lt_of_le_of_lt (hn₀ n hn a b ha0 ha1 hb0 hb1) (by linarith)
  have hPM : (∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Tendsto (fun n => bernoulliAvg a b (fun I J => |(subRank (kronProd (A n)) I J : ℝ) /
          ((∏ i, d n i : ℕ) : ℝ) - min a b|)) atTop (𝓝 0)) →
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop := by
    intro hP
    have h := hP (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [min_self] at h
    have hlow : ∀ n, (0 : ℝ) ≤ 1 / 2 - bernoulliAvg (1 / 2) (1 / 2)
        (fun I J => (subRank (kronProd (A n)) I J : ℝ)) / ((∏ i, d n i : ℕ) : ℝ) := fun n => by
      have h0 := (thm_mixed_rank_upper D (L n) (k n) (d n) (A n) (hd n) (hA n) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      rwa [min_self] at h0
    have hup : ∀ n, 1 / 2 - bernoulliAvg (1 / 2) (1 / 2)
        (fun I J => (subRank (kronProd (A n)) I J : ℝ)) / ((∏ i, d n i : ℕ) : ℝ) ≤
        bernoulliAvg (1 / 2) (1 / 2) (fun I J => |(subRank (kronProd (A n)) I J : ℝ) /
          ((∏ i, d n i : ℕ) : ℝ) - 1 / 2|) := fun n =>
      sub_le_bernoulliAvg_abs (kronProd (A n)) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (1 / 2) ((∏ i, d n i : ℕ) : ℝ)
    have hsq : Tendsto (fun n => 1 / 2 - bernoulliAvg (1 / 2) (1 / 2)
        (fun I J => (subRank (kronProd (A n)) I J : ℝ)) / ((∏ i, d n i : ℕ) : ℝ)) atTop
        (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hlow hup
    have hc : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
    have hT := hc.sub hsq
    simp only [sub_sub_cancel, sub_zero] at hT
    exact thm_mixed_rank_half hd hT
  exact ⟨⟨fun hU => hPM (hUP hU), hMU⟩, ⟨hPM, fun hM => hUP (hMU hM)⟩⟩

end P0024Mixed
