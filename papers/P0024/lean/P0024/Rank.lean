module

public import P0024.Avg

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061

universe u

variable {K : Type u} [Field K]

theorem cor_rank_prob {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      bernoulliAvg a b (fun I J =>
          if τ ≤ |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b| then (1 : ℝ)
          else 0) ≤ ε ∧
        uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊b * (d : ℝ) ^ k⌋₊ (fun I J =>
          if τ ≤ |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b| then (1 : ℝ)
          else 0) ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := thm_rank_limit K d A hA hA' (τ * ε) (mul_pos hτ hε)
  refine ⟨k₀, fun k hk a b ha0 ha1 hb0 hb1 => ?_⟩
  obtain ⟨-, h2, h3⟩ := hk₀ k hk a b ha0 ha1 hb0 hb1
  have hind : ∀ x : ℝ, (if τ ≤ |x| then (1 : ℝ) else 0) ≤ 0 + τ⁻¹ * |x| := fun x => by
    split_ifs with h
    · rw [zero_add, ← div_eq_inv_mul]
      exact (one_le_div hτ).mpr h
    · rw [zero_add]
      exact mul_nonneg (inv_nonneg.mpr hτ.le) (abs_nonneg x)
  have hfin : ∀ X : ℝ, X ≤ τ * ε → 0 + τ⁻¹ * X ≤ ε := fun X hX => by
    rw [zero_add, inv_mul_le_iff₀ hτ]
    exact hX
  constructor
  · calc bernoulliAvg a b (fun I J =>
          if τ ≤ |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b| then (1 : ℝ)
          else 0)
        ≤ bernoulliAvg a b (fun I J =>
          0 + τ⁻¹ * |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b|) :=
          bernoulliAvg_mono ha0 ha1 hb0 hb1 fun I J => hind _
      _ = 0 + τ⁻¹ * bernoulliAvg a b (fun I J =>
          |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b|) :=
          bernoulliAvg_affine a b 0 τ⁻¹ _
      _ ≤ ε := hfin _ h2
  · calc uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊b * (d : ℝ) ^ k⌋₊ (fun I J =>
          if τ ≤ |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b| then (1 : ℝ)
          else 0)
        ≤ uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊b * (d : ℝ) ^ k⌋₊ (fun I J =>
          0 + τ⁻¹ * |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b|) :=
          uniformAvg_le_of_le fun I _ J _ => hind _
      _ = 0 + τ⁻¹ * uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊b * (d : ℝ) ^ k⌋₊ (fun I J =>
          |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b|) :=
          uniformAvg_affine (floor_mul_pow_le ha1) (floor_mul_pow_le hb1) 0 τ⁻¹ _
      _ ≤ ε := hfin _ h3

theorem cor_rank_deficiency {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      bernoulliAvg a b (fun I J =>
          (((min I.card J.card : ℕ) : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k) ≤ ε ∧
        uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊b * (d : ℝ) ^ k⌋₊ (fun I J =>
          (((min I.card J.card : ℕ) : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k) ≤ ε ∧
        |uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊b * (d : ℝ) ^ k⌋₊
            (fun I J => (subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k) - min a b| ≤ ε := by
  have hd2 := two_le_of_not_isMonomial hA hA'
  obtain ⟨k₀, hk₀⟩ := thm_rank_limit K d A hA hA' ε hε
  refine ⟨k₀, fun k hk a b ha0 ha1 hb0 hb1 => ?_⟩
  obtain ⟨h1, -, h3⟩ := hk₀ k hk a b ha0 ha1 hb0 hb1
  have hN : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < d)) k
  have hL : bernoulliAvg a b (fun I J =>
      ((I.card : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k) =
      a - bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k := by
    rw [bernoulliAvg_div_const, bernoulliAvg_sub, bernoulliAvg_card_left, Nat.cast_pow, sub_div,
      mul_div_cancel_right₀ _ hN.ne']
  have hR : bernoulliAvg a b (fun I J =>
      ((J.card : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k) =
      b - bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k := by
    rw [bernoulliAvg_div_const, bernoulliAvg_sub, bernoulliAvg_card_right, Nat.cast_pow, sub_div,
      mul_div_cancel_right₀ _ hN.ne']
  have hmL : bernoulliAvg a b (fun I J =>
      (((min I.card J.card : ℕ) : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k) ≤
      bernoulliAvg a b (fun I J => ((I.card : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k) :=
    bernoulliAvg_mono ha0 ha1 hb0 hb1 fun I J => div_le_div_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.mpr (min_le_left _ _)) _) hN.le
  have hmR : bernoulliAvg a b (fun I J =>
      (((min I.card J.card : ℕ) : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k) ≤
      bernoulliAvg a b (fun I J => ((J.card : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k) :=
    bernoulliAvg_mono ha0 ha1 hb0 hb1 fun I J => div_le_div_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.mpr (min_le_right _ _)) _) hN.le
  rw [hL] at hmL
  rw [hR] at hmR
  have habs := abs_le.mp h1
  refine ⟨?_, ?_, (abs_uniformAvg_sub_le (floor_mul_pow_le ha1) (floor_mul_pow_le hb1) _ _).trans
    h3⟩
  · rcases le_total a b with hab | hab
    · rw [min_eq_left hab] at habs
      linarith [habs.1]
    · rw [min_eq_right hab] at habs
      linarith [habs.1]
  · refine le_trans (uniformAvg_le_of_le fun I hI J hJ => ?_) h3
    rw [Finset.mem_powersetCard] at hI hJ
    have hIa : (I.card : ℝ) ≤ a * (d : ℝ) ^ k := by
      rw [hI.2]
      exact Nat.floor_le (mul_nonneg ha0 hN.le)
    have hJb : (J.card : ℝ) ≤ b * (d : ℝ) ^ k := by
      rw [hJ.2]
      exact Nat.floor_le (mul_nonneg hb0 hN.le)
    have hm : ((min I.card J.card : ℕ) : ℝ) ≤ min a b * (d : ℝ) ^ k := by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab]
        exact (Nat.cast_le.mpr (min_le_left _ _)).trans hIa
      · rw [min_eq_right hab]
        exact (Nat.cast_le.mpr (min_le_right _ _)).trans hJb
    calc (((min I.card J.card : ℕ) : ℝ) - subRank (kronPow A k) I J) / (d : ℝ) ^ k
        ≤ (min a b * (d : ℝ) ^ k - subRank (kronPow A k) I J) / (d : ℝ) ^ k :=
          div_le_div_of_nonneg_right (sub_le_sub_right hm _) hN.le
      _ = min a b - (subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k := by
          rw [sub_div, mul_div_cancel_right₀ _ hN.ne']
      _ ≤ |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b| := by
          rw [abs_sub_comm]
          exact le_abs_self _

theorem cor_nonmonomial_iff {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) :
    (¬ IsMonomial A ↔ Tendsto (fun k : ℕ =>
        bernoulliAvg (1 / 2) (1 / 2) (fun I J => (subRank (kronPow A k) I J : ℝ)) /
          (d : ℝ) ^ k) atTop (𝓝 (1 / 2))) ∧
      (¬ IsMonomial A ↔ Tendsto (fun k : ℕ =>
        Real.logb 2 (minorCount (kronPow A k)) / (d : ℝ) ^ k) atTop (𝓝 2)) := by
  have hN : ∀ k : ℕ, (d : ℝ) ^ k ≠ 0 := fun k => (pow_pos (Nat.cast_pos.mpr hd) k).ne'
  constructor
  · constructor
    · intro hA'
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := thm_rank_limit K d A hA hA' (ε / 2) (half_pos hε)
      refine ⟨k₀, fun k hk => ?_⟩
      have h := (hk₀ k hk (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).1
      rw [min_self] at h
      rw [Real.dist_eq]
      linarith
    · intro h hM
      have hc : ∀ k : ℕ, (1 / 4 : ℝ) = bernoulliAvg (1 / 2) (1 / 2)
          (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k := fun k => by
        rw [monomial_bernoulliAvg hM k, mul_div_cancel_right₀ _ (hN k)]
        norm_num
      have h' := tendsto_nhds_unique h (tendsto_const_nhds.congr hc)
      norm_num at h'
  · constructor
    · intro hA'
      exact (thm_minors_growth K d A hA hA').1
    · intro h hM
      have hc : ∀ k : ℕ, (1 : ℝ) = Real.logb 2 (minorCount (kronPow A k)) / (d : ℝ) ^ k :=
        fun k => by
          rw [monomial_minorCount hM k, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
            Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_pow, div_self (hN k)]
      have h' := tendsto_nhds_unique h (tendsto_const_nhds.congr hc)
      norm_num at h'

theorem cor_triangular_kernel :
    IsUnit !![(1 : K), 1; 0, 1] ∧ ¬ IsMonomial !![(1 : K), 1; 0, 1] := by
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  · rintro ⟨h, -⟩
    obtain ⟨j, -, hj⟩ := h 0
    have h0 := hj 0 (by simp)
    have h1 := hj 1 (by simp)
    exact absurd (h0.trans h1.symm) (by decide)

theorem cor_triangular_failure {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) {e : ℝ}
    (he : 0 < e) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      a * (1 - b) - e ≤ bernoulliAvg a b (fun I J =>
        if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (0 : ℝ)
        else 1) := by
  have hg : Tendsto (fun k : ℕ => (b - a) ^ 2 * (2 : ℝ) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop (pow_pos (sub_pos.mpr hab) 2)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ht : Tendsto (fun k : ℕ => 2 / ((b - a) ^ 2 * (2 : ℝ) ^ k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 e he)
  refine ⟨k₀, fun k hk => ?_⟩
  have h1 := thm_rank_triangular K k a b ha hab hb
  have e1 : bernoulliAvg a b (fun I J =>
      if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (0 : ℝ)
      else 1) = 1 + (-1) * bernoulliAvg a b (fun I J =>
      if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (1 : ℝ)
      else 0) := by
    rw [← bernoulliAvg_affine]
    congr 1
    funext I J
    split_ifs <;> ring
  rw [e1]
  have h2 := hk₀ k hk
  linarith

theorem cor_small_unit_monomial {d : ℕ} (hd : d ≤ 1) {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) : IsMonomial A := by
  by_contra h
  have := two_le_of_not_isMonomial hA h
  omega

theorem cor_kronPow_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) K) : kronPow A 0 = 1 := by
  have : Subsingleton (Fin (d ^ 0)) := by
    rw [pow_zero]
    infer_instance
  ext x y
  rw [Subsingleton.elim x y, Matrix.one_apply_eq]
  show ∏ l : Fin 0, A (finFunctionFinEquiv.symm y l) (finFunctionFinEquiv.symm y l) = 1
  exact Fin.prod_univ_zero _

theorem cor_minorCountOfSize_large {n : ℕ} (B : Matrix (Fin n) (Fin n) K) {L : ℕ}
    (hL : n < L) : minorCountOfSize B L = 0 := by
  have h := minorCountOfSize_le B L
  rw [Nat.choose_eq_zero_of_lt hL] at h
  simpa using h

end P0024
