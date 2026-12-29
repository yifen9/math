module

public import P0024.Rank

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061 Real

universe u

variable {K : Type u} [Field K]

theorem exists_binEntropy_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ binEntropy (2 * ε) / log 2 < δ := by
  have hc : Tendsto (fun e : ℝ => binEntropy (2 * e) / log 2) (𝓝 0) (𝓝 0) := by
    have h := ((binEntropy_continuous.comp (continuous_const_mul 2)).div_const
      (log 2)).tendsto 0
    simp only [Function.comp_apply, mul_zero, binEntropy_zero, zero_div] at h
    exact h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds hδ))
  have hε0 : 0 < min (ρ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  refine ⟨min (ρ / 2) (1 / 4), hε0, min_le_right _ _, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem uniform_deficiency_small {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ L : ℕ, L ≤ d ^ k →
      uniformAvg L L (fun I J => (L : ℝ) - subRank (kronPow A k) I J) ≤
        ε * ((d ^ k : ℕ) : ℝ) := by
  have hd2 := two_le_of_not_isMonomial hA hA'
  obtain ⟨k₀, hk₀⟩ := thm_rank_limit K d A hA hA' ε hε
  refine ⟨k₀, fun k hk L hL => ?_⟩
  have hN : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < d)) k
  have ha0 : 0 ≤ (L : ℝ) / (d : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) hN.le
  have ha1 : (L : ℝ) / (d : ℝ) ^ k ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hL)
  have hfl : ⌊(L : ℝ) / (d : ℝ) ^ k * (d : ℝ) ^ k⌋₊ = L := by
    rw [div_mul_cancel₀ _ hN.ne', Nat.floor_natCast]
  have hU := uniformAvg_sub_le A k hN ha0 ha1 (hk₀ k hk _ _ ha0 ha1 ha0 ha1).2.2
  rw [hfl] at hU
  exact hU

theorem tendsto_log_succ_div {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun k : ℕ => log ((d : ℝ) ^ k + 1) / (d : ℝ) ^ k) atTop (𝓝 0) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hN : Tendsto (fun k : ℕ => (d : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hd1
  have h := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 hN)
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, pow_one, one_mul]
  congr 1
  ring

theorem cor_minor_exponent_uniform {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {v : ℝ} (hv : 0 < v) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ L : ℕ, L ≤ d ^ k →
      |logb 2 (minorCountOfSize (kronPow A k) L) / (d : ℝ) ^ k -
        2 * binEntropy ((L : ℝ) / (d : ℝ) ^ k) / log 2| ≤ v := by
  classical
  have hd2 := two_le_of_not_isMonomial hA hA'
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hnpos : ∀ k : ℕ, 0 < d ^ k := fun k => pow_pos (by omega) k
  have hN : Tendsto (fun k : ℕ => (d : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hd1
  have hinv : Tendsto (fun k : ℕ => ((d : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have herr : Tendsto (fun k : ℕ => (2 * (log ((d : ℝ) ^ k + 1) / (d : ℝ) ^ k) +
      log 2 * ((d : ℝ) ^ k)⁻¹) / log 2) atTop (𝓝 0) := by
    have h := (((tendsto_log_succ_div hd2).const_mul 2).add
      (hinv.const_mul (log 2))).div_const (log 2)
    rw [mul_zero, mul_zero, add_zero, zero_div] at h
    exact h
  obtain ⟨ε, hε0, hε4, hHε⟩ := exists_binEntropy_small (half_pos hv)
  obtain ⟨k₀, hk₀⟩ := uniform_deficiency_small hA hA' (half_pos hε0)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 (v / 2) (half_pos hv))
  refine ⟨max k₀ k₁, fun k hk L hL => ?_⟩
  have hup := logb_minorCountOfSize_le (kronPow A k) (hnpos k) hL
  have hlo := logb_minorCountOfSize_ge (kronPow_isUnit hA k) (hnpos k) hL hε0 hε4
    (hk₀ k (le_of_max_le_left hk) L hL)
  rw [Nat.cast_pow] at hup hlo
  have he := hk₁ k (le_of_max_le_right hk)
  rw [abs_le]
  constructor <;> linarith

theorem cor_minor_exponent_tendsto {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {L : ℕ → ℕ} (hL : ∀ k, L k ≤ d ^ k) {a : ℝ}
    (ha : Tendsto (fun k : ℕ => (L k : ℝ) / (d : ℝ) ^ k) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ => logb 2 (minorCountOfSize (kronPow A k) (L k)) / (d : ℝ) ^ k) atTop
      (𝓝 (2 * binEntropy a / log 2)) := by
  have hg : Tendsto (fun k : ℕ => 2 * binEntropy ((L k : ℝ) / (d : ℝ) ^ k) / log 2) atTop
      (𝓝 (2 * binEntropy a / log 2)) :=
    (((binEntropy_continuous.tendsto a).comp ha).const_mul 2).div_const _
  have hdiff : Tendsto (fun k : ℕ => logb 2 (minorCountOfSize (kronPow A k) (L k)) /
      (d : ℝ) ^ k - 2 * binEntropy ((L k : ℝ) / (d : ℝ) ^ k) / log 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := cor_minor_exponent_uniform hA hA' (half_pos hε)
    refine ⟨k₀, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hk₀ k hk (L k) (hL k)) (half_lt_self hε)
  have h := hdiff.add hg
  rw [zero_add] at h
  refine h.congr fun k => ?_
  ring

theorem cor_nonsingular_fraction {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {v : ℝ} (hv : 0 < v) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ L : ℕ, L ≤ d ^ k →
      (2 : ℝ) ^ (-(v * (d : ℝ) ^ k)) ≤
          (minorCountOfSize (kronPow A k) L : ℝ) / (((d ^ k).choose L : ℕ) : ℝ) ^ 2 ∧
        (minorCountOfSize (kronPow A k) L : ℝ) / (((d ^ k).choose L : ℕ) : ℝ) ^ 2 ≤ 1 := by
  classical
  have hd2 := two_le_of_not_isMonomial hA hA'
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hnpos : ∀ k : ℕ, 0 < d ^ k := fun k => pow_pos (by omega) k
  have hNpos : ∀ k : ℕ, (0 : ℝ) < (d : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have hN : Tendsto (fun k : ℕ => (d : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hd1
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨ε, hε0, hε4, hHε⟩ := exists_binEntropy_small (half_pos hv)
  obtain ⟨k₀, hk₀⟩ := uniform_deficiency_small hA hA' (half_pos hε0)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hN (2 / v))
  refine ⟨max k₀ k₁, fun k hk L hL => ?_⟩
  have hC : (0 : ℝ) < (((d ^ k).choose L : ℕ) : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hL)) 2
  constructor
  · have hm := minorCountOfSize_ge (kronPow_isUnit hA k) (hnpos k) hL hε0 hε4 le_rfl
      (hk₀ k (le_of_max_le_left hk) L hL)
    rw [Nat.cast_pow] at hm
    have hvN : 2 ≤ (d : ℝ) ^ k * v := (div_le_iff₀ hv).mp (hk₁ k (le_of_max_le_right hk))
    have hH : binEntropy (2 * ε) ≤ v / 2 * log 2 := ((div_lt_iff₀ hlog2).mp hHε).le
    have h1 : (d : ℝ) ^ k * binEntropy (2 * ε) ≤ (d : ℝ) ^ k * (v / 2 * log 2) :=
      mul_le_mul_of_nonneg_left hH (hNpos k).le
    have h2 : log 2 * 2 ≤ log 2 * ((d : ℝ) ^ k * v) := mul_le_mul_of_nonneg_left hvN hlog2.le
    have e : 1 / (2 * exp ((d : ℝ) ^ k * binEntropy (2 * ε))) =
        exp (-(log 2 + (d : ℝ) ^ k * binEntropy (2 * ε))) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log two_pos, one_div]
    calc (2 : ℝ) ^ (-(v * (d : ℝ) ^ k))
        ≤ 1 / (2 * exp ((d : ℝ) ^ k * binEntropy (2 * ε))) := by
          rw [e, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
          linarith
      _ ≤ (minorCountOfSize (kronPow A k) L : ℝ) / (((d ^ k).choose L : ℕ) : ℝ) ^ 2 := by
          rw [le_div_iff₀ hC]
          calc 1 / (2 * exp ((d : ℝ) ^ k * binEntropy (2 * ε))) *
                (((d ^ k).choose L : ℕ) : ℝ) ^ 2 =
              (((d ^ k).choose L : ℕ) : ℝ) ^ 2 /
                (2 * exp ((d : ℝ) ^ k * binEntropy (2 * ε))) := by ring
            _ ≤ _ := hm
  · rw [div_le_one hC]
    exact_mod_cast minorCountOfSize_le (kronPow A k) L

theorem cor_monomial_layer {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsMonomial A)
    (k L : ℕ) : minorCountOfSize (kronPow A k) L = (d ^ k).choose L := by
  obtain ⟨τ, c, hc, hB⟩ := kronPow_of_isMonomial hA k
  have e : {q : Finset (Fin (d ^ k)) × Finset (Fin (d ^ k)) //
      q.1.card = L ∧ minor (kronPow A k) q.1 q.2 ≠ 0} ≃
      {I : Finset (Fin (d ^ k)) // I.card = L} :=
    { toFun := fun q => ⟨q.1.1, q.2.1⟩
      invFun := fun I => ⟨(I.1, I.1.map τ.toEmbedding), I.2,
        (minor_ne_zero_iff_of_perm τ c hc hB _ _).mpr rfl⟩
      left_inv := fun q => by
        obtain ⟨⟨I, J⟩, h1, h2⟩ := q
        have hJ := (minor_ne_zero_iff_of_perm τ c hc hB I J).mp h2
        subst hJ
        rfl
      right_inv := fun I => rfl }
  unfold minorCountOfSize
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

theorem cor_monomial_layer_exponent {d : ℕ} (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) K}
    (hA : IsMonomial A) {L : ℕ → ℕ} (hL : ∀ k, L k ≤ d ^ k) {a : ℝ}
    (ha : Tendsto (fun k : ℕ => (L k : ℝ) / (d : ℝ) ^ k) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ => logb 2 (minorCountOfSize (kronPow A k) (L k)) / (d : ℝ) ^ k) atTop
      (𝓝 (binEntropy a / log 2)) := by
  have hnpos : ∀ k : ℕ, 0 < d ^ k := fun k => pow_pos (by omega) k
  have hNpos : ∀ k : ℕ, (0 : ℝ) < (d : ℝ) ^ k := fun k => by exact_mod_cast hnpos k
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hH : Tendsto (fun k : ℕ => binEntropy ((L k : ℝ) / (d : ℝ) ^ k) / log 2) atTop
      (𝓝 (binEntropy a / log 2)) :=
    ((binEntropy_continuous.tendsto a).comp ha).div_const _
  have hlow : Tendsto (fun k : ℕ => binEntropy ((L k : ℝ) / (d : ℝ) ^ k) / log 2 -
      log ((d : ℝ) ^ k + 1) / (d : ℝ) ^ k / log 2) atTop (𝓝 (binEntropy a / log 2)) := by
    have h := hH.sub ((tendsto_log_succ_div hd).div_const (log 2))
    rw [zero_div, sub_zero] at h
    exact h
  have e : ∀ k : ℕ, logb 2 (minorCountOfSize (kronPow A k) (L k)) / (d : ℝ) ^ k =
      log (((d ^ k).choose (L k) : ℕ) : ℝ) / (d : ℝ) ^ k / log 2 := fun k => by
    rw [cor_monomial_layer hA k (L k), ← log_div_log]
    ring
  have hcpos : ∀ k : ℕ, (0 : ℝ) < (((d ^ k).choose (L k) : ℕ) : ℝ) := fun k =>
    Nat.cast_pos.mpr (Nat.choose_pos (hL k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hH (fun k => ?_) (fun k => ?_)
  · refine le_of_le_of_eq ?_ (e k).symm
    have hc := exp_div_le_choose (d ^ k) (L k) (hL k) (hnpos k)
    rw [Nat.cast_pow] at hc
    have hl := log_le_log (by positivity) hc
    rw [log_div (exp_pos _).ne' (by positivity), log_exp] at hl
    have h1 : binEntropy ((L k : ℝ) / (d : ℝ) ^ k) - log ((d : ℝ) ^ k + 1) / (d : ℝ) ^ k ≤
        log (((d ^ k).choose (L k) : ℕ) : ℝ) / (d : ℝ) ^ k := by
      rw [le_div_iff₀ (hNpos k), sub_mul, div_mul_cancel₀ _ (hNpos k).ne']
      linarith
    calc binEntropy ((L k : ℝ) / (d : ℝ) ^ k) / log 2 -
          log ((d : ℝ) ^ k + 1) / (d : ℝ) ^ k / log 2 =
        (binEntropy ((L k : ℝ) / (d : ℝ) ^ k) - log ((d : ℝ) ^ k + 1) / (d : ℝ) ^ k) /
          log 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hlog2.le
  · refine le_of_eq_of_le (e k) ?_
    have hc := choose_le_exp (d ^ k) (L k) (hL k) (hnpos k)
    rw [Nat.cast_pow] at hc
    have hl := log_le_log (hcpos k) hc
    rw [log_exp] at hl
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    rw [div_le_iff₀ (hNpos k)]
    linarith

end P0024
