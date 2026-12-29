module

public import P0024Mixed.Theorems

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements

universe u

theorem cor_mixed_abs_bern (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    bernoulliAvg a b
        (fun I J => |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|) ≤
      6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) + c +
        1 / (4 * ((∏ i, d i : ℕ) : ℝ) * c) := by
  have hN : 0 < ∏ i, d i := Finset.prod_pos fun i _ => (hd i).1
  have h1 := B0061.bernoulliAvg_abs_le (kronProd A) hN ha0 ha1 hb0 hb1 hc
  have h2 := (thm_mixed_rank_upper D K k d A hd hA a b ha0 ha1 hb0 hb1).2
  linarith

theorem cor_mixed_abs_uniform (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {e : ℝ} (he : 0 < e) :
    uniformAvg ⌊a * ((∏ i, d i : ℕ) : ℝ)⌋₊ ⌊b * ((∏ i, d i : ℕ) : ℝ)⌋₊
        (fun I J => |(subRank (kronProd A) I J : ℝ) / ((∏ i, d i : ℕ) : ℝ) - min a b|) ≤
      e + 6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) +
        1 / (2 * e ^ 2 * ((∏ i, d i : ℕ) : ℝ)) + 1 / ((∏ i, d i : ℕ) : ℝ) := by
  have hN : 0 < ∏ i, d i := Finset.prod_pos fun i _ => (hd i).1
  exact B0061.uniformAvg_abs_le (kronProd A) hN
    (fun a b ha0 ha1 hb0 hb1 => (thm_mixed_rank_upper D K k d A hd hA a b ha0 ha1 hb0 hb1).2)
    ha0 ha1 hb0 hb1 he

theorem cor_mixed_profile (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ min (s + t) 1 - B0061.normExpRank (kronProd A) s t ∧
      min (s + t) 1 - B0061.normExpRank (kronProd A) s t ≤
        6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) := by
  have hN : 0 < ∏ i, d i := Finset.prod_pos fun i _ => (hd i).1
  have h := thm_mixed_rank_upper D K k d A hd hA (1 - s) t (by linarith) (by linarith) ht0 ht1
  rw [B0157.deficit_eq (kronProd A) hN, sub_sub_cancel] at h
  exact h

theorem normExpRank_kronProd_const {K : Type u} [Field K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K)
    (k : ℕ) (s t : ℝ) :
    B0061.normExpRank (kronProd fun _ : Fin k => A) s t = B0061.normExpRank (kronPow A k) s t := by
  rw [B0157.kronProd_eq_submatrix, B0061.normExpRank_submatrix,
    ← B0061.kronNormRank_eq_normExpRank]
  rfl

theorem nonMonomialCount_const {K : Type u} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA' : ¬ IsMonomial A) (k : ℕ) : nonMonomialCount (fun _ : Fin k => A) = k := by
  unfold nonMonomialCount
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => hA'), Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem cor_power_rate {K : Type u} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) (hA' : ¬ IsMonomial A) (k : ℕ) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ min a b - bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k ∧
      min a b - bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k ≤
        6000 * ((d : ℝ) + 1) ^ 2 * 2 ^ d / Real.sqrt (Real.log (2 + k)) := by
  have hd2 := B0061.two_le_of_not_isMonomial hA hA'
  have hN : 0 < ∏ _i : Fin k, d := Finset.prod_pos fun _ _ => by omega
  have hP : 0 < d ^ k := pow_pos (by omega) k
  have h : 0 ≤ min a b - bernoulliAvg a b
        (fun I J => (subRank (kronProd fun _ : Fin k => A) I J : ℝ)) /
          ((∏ _i : Fin k, d : ℕ) : ℝ) ∧
      min a b - bernoulliAvg a b
          (fun I J => (subRank (kronProd fun _ : Fin k => A) I J : ℝ)) /
            ((∏ _i : Fin k, d : ℕ) : ℝ) ≤
        6000 * ((d : ℝ) + 1) ^ 2 * 2 ^ d /
          Real.sqrt (Real.log (2 + nonMonomialCount fun _ : Fin k => A)) :=
    thm_mixed_rank_upper d K k (fun _ => d) (fun _ => A) (fun _ => ⟨by omega, le_rfl⟩)
      (fun _ => hA) a b ha0 ha1 hb0 hb1
  rw [nonMonomialCount_const hA' k, B0157.deficit_eq _ hN, normExpRank_kronProd_const,
    ← B0157.deficit_eq _ hP, Nat.cast_pow] at h
  exact h

theorem cor_power_profile {K : Type u} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) (hA' : ¬ IsMonomial A) (k : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ min (s + t) 1 - B0061.kronNormRank A k s t ∧
      min (s + t) 1 - B0061.kronNormRank A k s t ≤
        6000 * ((d : ℝ) + 1) ^ 2 * 2 ^ d / Real.sqrt (Real.log (2 + k)) := by
  have hd2 := B0061.two_le_of_not_isMonomial hA hA'
  have hP : 0 < d ^ k := pow_pos (by omega) k
  have h := cor_power_rate hA hA' k (a := 1 - s) (b := t) (by linarith) (by linarith) ht0 ht1
  rw [← Nat.cast_pow, B0157.deficit_eq _ hP, sub_sub_cancel,
    ← B0061.kronNormRank_eq_normExpRank] at h
  exact h

theorem sub_le_bernoulliAvg_abs {K : Type u} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (c N : ℝ) :
    c - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / N ≤
      bernoulliAvg a b (fun I J => |(subRank B I J : ℝ) / N - c|) := by
  have hc : bernoulliAvg a b (fun _ _ : Finset (Fin n) => c) = c := by
    rw [B0061.bernoulliAvg_eq_bern]
    simp only [B0061.bern_const]
  have h1 := B0157.bernoulliAvg_add a b (fun _ _ => c)
    (fun I J => (-1 / N) * (subRank B I J : ℝ))
  have h2 := B0157.bernoulliAvg_const_mul a b (-1 / N) (fun I J => (subRank B I J : ℝ))
  have h3 : bernoulliAvg a b (fun I J => c + (-1 / N) * (subRank B I J : ℝ)) ≤
      bernoulliAvg a b (fun I J => |(subRank B I J : ℝ) / N - c|) :=
    B0061.bernoulliAvg_mono ha0 ha1 hb0 hb1 fun I J => by
      rw [show c + -1 / N * (subRank B I J : ℝ) = -((subRank B I J : ℝ) / N - c) by ring]
      exact neg_le_abs _
  rw [h1, h2, hc] at h3
  have e : c - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / N =
      c + -1 / N * bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) := by ring
  rw [e]
  exact h3

theorem cor_triangular_sqrt (K : Type u) [Field K] {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    a * (1 - a) / 2 ≤ Real.sqrt k * (a - bernoulliAvg a a
      (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k) := by
  have h := prop_triangular_deficit_rate K k hk a ha0 ha1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a - bernoulliAvg a a
      (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k := ⟨_, rfl⟩
  rw [← hδ] at h ⊢
  have hc : (((k + 1) / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : (k + 1) / 2 ≤ k)
  have hcpos : (0 : ℝ) < (((k + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (k + 1) / 2)
  have hs : Real.sqrt ((k + 1) / 2 : ℕ) ≤ Real.sqrt k := Real.sqrt_le_sqrt hc
  have hspos : 0 < Real.sqrt ((k + 1) / 2 : ℕ) := Real.sqrt_pos.mpr hcpos
  have hnn : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  rw [div_le_iff₀ (by positivity)] at h
  have hδ0 : 0 ≤ δ := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) (mul_pos two_pos hspos)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hs hδ0]

theorem cor_triangular_abs (K : Type u) [Field K] {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    a * (1 - a) / 2 ≤ Real.sqrt k * bernoulliAvg a a
      (fun I J => |(subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ) / 2 ^ k - a|) := by
  have h1 := cor_triangular_sqrt K hk ha0 ha1
  have h2 := sub_le_bernoulliAvg_abs (kronPow !![(1 : K), 1; 0, 1] k) ha0 ha1 ha0 ha1 a (2 ^ k)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

end P0024Mixed
