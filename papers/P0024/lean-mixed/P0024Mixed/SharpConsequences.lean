module

public import P0024Mixed.SharpRate
public import P0024Mixed.Errors
public import P0024Mixed.Threshold

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements

universe u

theorem cor_mixed_abs_bern_sharp (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    bernoulliAvg a b
        (fun I J => |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|) ≤
      13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) + c +
        1 / (4 * ((∏ i, d i : ℕ) : ℝ) * c) := by
  have hN : 0 < ∏ i, d i := Finset.prod_pos fun i _ => (hd i).1
  have h1 := B0061.bernoulliAvg_abs_le (kronProd A) hN ha0 ha1 hb0 hb1 hc
  have h2 := (thm_mixed_rank_sharp D K k d A hd hA a b ha0 ha1 hb0 hb1).2
  linarith

theorem cor_mixed_abs_uniform_sharp (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {e : ℝ} (he : 0 < e) :
    uniformAvg ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊
        (fun I J => |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|) ≤
      e + 13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) +
        1 / (2 * e ^ 2 * ((∏ i, d i : ℕ) : ℝ)) + 1 / ((∏ i, d i : ℕ) : ℝ) := by
  have hN : 0 < ∏ i, d i := Finset.prod_pos fun i _ => (hd i).1
  exact B0061.uniformAvg_abs_le (kronProd A) hN
    (fun a b ha0 ha1 hb0 hb1 => (thm_mixed_rank_sharp D K k d A hd hA a b ha0 ha1 hb0 hb1).2)
    ha0 ha1 hb0 hb1 he

theorem cor_mixed_profile_sharp (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ min (s + t) 1 - B0061.normExpRank (kronProd A) s t ∧
      min (s + t) 1 - B0061.normExpRank (kronProd A) s t ≤
        13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) := by
  have hN : 0 < ∏ i, d i := Finset.prod_pos fun i _ => (hd i).1
  have h := thm_mixed_rank_sharp D K k d A hd hA (1 - s) t (by linarith) (by linarith) ht0 ht1
  rw [B0157.deficit_eq (kronProd A) hN, sub_sub_cancel] at h
  exact h

theorem cor_mixed_prob_bern_sharp (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    bernoulliAvg a b (fun I J => if τ ≤ |(subRank (kronProd A) I J : ℝ) /
        ((∏ i, d i : ℕ) : ℝ) - min a b| then (1 : ℝ) else 0) ≤
      (13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) + c +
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
    _ ≤ 1 / τ * (13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
          Real.sqrt (Real.log (2 + nonMonomialCount A)) + c +
        1 / (4 * ((∏ i, d i : ℕ) : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left (cor_mixed_abs_bern_sharp D A hd hA ha0 ha1 hb0 hb1 hc) hτ'
    _ = _ := by ring

theorem cor_mixed_prob_uniform_sharp (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {e τ : ℝ} (he : 0 < e) (hτ : 0 < τ) :
    uniformAvg ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊
        (fun I J => if τ ≤ |(subRank (kronProd A) I J : ℝ) /
          ((∏ i, d i : ℕ) : ℝ) - min a b| then (1 : ℝ) else 0) ≤
      (e + 13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) +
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
      ≤ 1 / τ * (e + 13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
          Real.sqrt (Real.log (2 + nonMonomialCount A)) +
          1 / (2 * e ^ 2 * ((∏ i, d i : ℕ) : ℝ)) + 1 / ((∏ i, d i : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (cor_mixed_abs_uniform_sharp D A hd hA ha0 ha1 hb0 hb1 he) hτ'
    _ = _ := by ring

theorem cor_mixed_deficiency_sharp (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ bernoulliAvg a b (fun I J =>
        (min (I.card : ℝ) J.card - subRank (kronProd A) I J) / ((∏ i, d i : ℕ) : ℝ)) ∧
      bernoulliAvg a b (fun I J =>
          (min (I.card : ℝ) J.card - subRank (kronProd A) I J) / ((∏ i, d i : ℕ) : ℝ)) ≤
        13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) := by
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
  have h3 := (thm_mixed_rank_sharp D K k d A hd hA a b ha0 ha1 hb0 hb1).2
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at h3
    linarith
  · rw [min_eq_right hba] at h3
    linarith

theorem cor_mixed_bias_uniform_sharp (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {e : ℝ} (he : 0 < e) :
    |uniformAvg ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊
        (fun I J => (subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ)) - min a b| ≤
      e + 13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) +
        1 / (2 * e ^ 2 * ((∏ i, d i : ℕ) : ℝ)) + 1 / ((∏ i, d i : ℕ) : ℝ) :=
  (abs_uniformAvg_sub_le (floor_mul_le_self ha1 _) (floor_mul_le_self hb1 _) _ _).trans
    (cor_mixed_abs_uniform_sharp D A hd hA ha0 ha1 hb0 hb1 he)

theorem cor_mixed_threshold_sharp (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {c : ℝ} (hc : 0 < c) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s + t ≤ 1 - c → 1 - 13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
        Real.sqrt (Real.log (2 + nonMonomialCount A)) / c ≤ B0061.meanGain (kronProd A) s t) ∧
      (1 + c ≤ s + t → B0061.meanGain (kronProd A) s t ≤ 13 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
        Real.sqrt (Real.log (2 + nonMonomialCount A)) / c) :=
  secant_threshold (kronProd A) hc
    (fun _ _ hs0 hs1 ht0 ht1 => (cor_mixed_profile_sharp D A hd hA hs0 hs1 ht0 ht1).2)
    hs0 hs1 ht0 ht1

theorem cor_power_threshold_sharp {K : Type u} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) (hA' : ¬ IsMonomial A) (k : ℕ) {c : ℝ} (hc : 0 < c) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s + t ≤ 1 - c → 1 - 13 * ((d : ℝ) + 1) ^ 2 * 2 ^ d / Real.sqrt (Real.log (2 + k)) / c ≤
        B0061.meanGain (B0061.wordKron A k) s t) ∧
      (1 + c ≤ s + t → B0061.meanGain (B0061.wordKron A k) s t ≤
        13 * ((d : ℝ) + 1) ^ 2 * 2 ^ d / Real.sqrt (Real.log (2 + k)) / c) :=
  secant_threshold (B0061.wordKron A k) hc
    (fun _ _ hs0 hs1 ht0 ht1 => (cor_power_profile_sharp hA hA' k hs0 hs1 ht0 ht1).2)
    hs0 hs1 ht0 ht1

end P0024Mixed
