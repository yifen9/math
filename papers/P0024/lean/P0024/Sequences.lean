module

public import P0024.Minors

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061 Real

universe u

theorem uniformAvg_sub_le_of_abs {F : Type*} [Field F] {n : ℕ} (B : Matrix (Fin n) (Fin n) F)
    (hn : 0 < n) {a ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h : uniformAvg ⌊a * (n : ℝ)⌋₊ ⌊a * (n : ℝ)⌋₊
      (fun I J => |(subRank B I J : ℝ) / (n : ℝ) - min a a|) ≤ ε) :
    uniformAvg ⌊a * (n : ℝ)⌋₊ ⌊a * (n : ℝ)⌋₊
      (fun I J => (⌊a * (n : ℝ)⌋₊ : ℝ) - subRank B I J) ≤ ε * (n : ℝ) := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : ⌊a * (n : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hLa : ((⌊a * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (by positivity)
  calc uniformAvg ⌊a * (n : ℝ)⌋₊ ⌊a * (n : ℝ)⌋₊
        (fun I J => (⌊a * (n : ℝ)⌋₊ : ℝ) - subRank B I J) ≤
      uniformAvg ⌊a * (n : ℝ)⌋₊ ⌊a * (n : ℝ)⌋₊ (fun I J => 0 + (n : ℝ) *
        |(subRank B I J : ℝ) / (n : ℝ) - min a a|) :=
      uniformAvg_le_of_le fun I _ J _ => by
        rw [min_self, zero_add]
        have h1 : a - (subRank B I J : ℝ) / (n : ℝ) ≤ |(subRank B I J : ℝ) / (n : ℝ) - a| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        have h2 : (n : ℝ) * (a - (subRank B I J : ℝ) / (n : ℝ)) =
            a * (n : ℝ) - subRank B I J := by
          rw [mul_sub, mul_div_cancel₀ _ hN.ne', mul_comm]
        have h3 := mul_le_mul_of_nonneg_left h1 hN.le
        linarith
    _ = 0 + (n : ℝ) * uniformAvg ⌊a * (n : ℝ)⌋₊ ⌊a * (n : ℝ)⌋₊
        (fun I J => |(subRank B I J : ℝ) / (n : ℝ) - min a a|) :=
      uniformAvg_affine hL hL 0 _ _
    _ ≤ ε * (n : ℝ) := by
      rw [zero_add, mul_comm ε]
      exact mul_le_mul_of_nonneg_left h hN.le

theorem minorCountOfSize_of_perm {F : Type*} [Field F] {N : ℕ} (τ : Equiv.Perm (Fin N))
    (c : Fin N → F) (hc : ∀ x, c x ≠ 0) {B : Matrix (Fin N) (Fin N) F}
    (hB : ∀ x y, B x y = if y = τ x then c x else 0) (L : ℕ) :
    minorCountOfSize B L = N.choose L := by
  have e : {q : Finset (Fin N) × Finset (Fin N) // q.1.card = L ∧ minor B q.1 q.2 ≠ 0} ≃
      {I : Finset (Fin N) // I.card = L} :=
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

theorem minorCount_of_perm {F : Type*} [Field F] {N : ℕ} (τ : Equiv.Perm (Fin N))
    (c : Fin N → F) (hc : ∀ x, c x ≠ 0) {B : Matrix (Fin N) (Fin N) F}
    (hB : ∀ x y, B x y = if y = τ x then c x else 0) :
    minorCount B = 2 ^ N := by
  have e : {q : Finset (Fin N) × Finset (Fin N) // q.2 = q.1.map τ.toEmbedding} ≃
      Finset (Fin N) :=
    { toFun := fun q => q.1.1
      invFun := fun I => ⟨(I, I.map τ.toEmbedding), rfl⟩
      left_inv := fun q => by
        obtain ⟨⟨I, J⟩, h⟩ := q
        dsimp only at h
        subst h
        rfl
      right_inv := fun I => rfl }
  have e1 : {q : Finset (Fin N) × Finset (Fin N) // minor B q.1 q.2 ≠ 0} ≃
      {q : Finset (Fin N) × Finset (Fin N) // q.2 = q.1.map τ.toEmbedding} :=
    Equiv.subtypeEquivRight fun q => minor_ne_zero_iff_of_perm τ c hc hB q.1 q.2
  unfold minorCount
  rw [Nat.card_congr e1, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_finset,
    Fintype.card_fin]

section Seq

variable {K : ℕ → Type u} [∀ j, Field (K j)] {n : ℕ → ℕ}

theorem seq_deficiency_small (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) (K j))
    (hn : Tendsto n atTop atTop)
    (hU : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      uniformAvg ⌊a * (n j : ℝ)⌋₊ ⌊a * (n j : ℝ)⌋₊
        (fun I J => |(subRank (B j) I J : ℝ) / (n j : ℝ) - min a a|) ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → 0 < n j ∧ ∀ L : ℕ, L ≤ n j →
      uniformAvg L L (fun I J => (L : ℝ) - subRank (B j) I J) ≤ ε * (n j : ℝ) := by
  obtain ⟨j₀, hj₀⟩ := hU ε hε
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp (hn.eventually_ge_atTop 1)
  refine ⟨max j₀ j₁, fun j hj => ?_⟩
  have hpos : 0 < n j := by
    have := hj₁ j (le_of_max_le_right hj)
    omega
  refine ⟨hpos, fun L hL => ?_⟩
  have hN : (0 : ℝ) < n j := Nat.cast_pos.mpr hpos
  have ha0 : 0 ≤ (L : ℝ) / (n j : ℝ) := div_nonneg (Nat.cast_nonneg _) hN.le
  have ha1 : (L : ℝ) / (n j : ℝ) ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hL)
  have hfl : ⌊(L : ℝ) / (n j : ℝ) * (n j : ℝ)⌋₊ = L := by
    rw [div_mul_cancel₀ _ hN.ne', Nat.floor_natCast]
  have h := uniformAvg_sub_le_of_abs (B j) hpos ha0 ha1
    (hj₀ j (le_of_max_le_left hj) _ ha0 ha1)
  rw [hfl] at h
  exact h

theorem seq_log_succ_div (hn : Tendsto n atTop atTop) :
    Tendsto (fun j : ℕ => log ((n j : ℝ) + 1) / (n j : ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun j : ℕ => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 hN)
  refine h.congr fun j => ?_
  simp only [Function.comp_apply, pow_one, one_mul]
  congr 1
  ring

theorem seq_minor_exponent_uniform (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) (K j))
    (hB : ∀ j, IsUnit (B j)) (hn : Tendsto n atTop atTop)
    (hU : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      uniformAvg ⌊a * (n j : ℝ)⌋₊ ⌊a * (n j : ℝ)⌋₊
        (fun I J => |(subRank (B j) I J : ℝ) / (n j : ℝ) - min a a|) ≤ ε)
    {v : ℝ} (hv : 0 < v) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ L : ℕ, L ≤ n j →
      |logb 2 (minorCountOfSize (B j) L) / (n j : ℝ) -
        2 * binEntropy ((L : ℝ) / (n j : ℝ)) / log 2| ≤ v := by
  classical
  have hN : Tendsto (fun j : ℕ => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hinv : Tendsto (fun j : ℕ => ((n j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have herr : Tendsto (fun j : ℕ => (2 * (log ((n j : ℝ) + 1) / (n j : ℝ)) +
      log 2 * ((n j : ℝ))⁻¹) / log 2) atTop (𝓝 0) := by
    have h := (((seq_log_succ_div hn).const_mul 2).add (hinv.const_mul (log 2))).div_const
      (log 2)
    rw [mul_zero, mul_zero, add_zero, zero_div] at h
    exact h
  obtain ⟨ε, hε0, hε4, hHε⟩ := exists_binEntropy_small (half_pos hv)
  obtain ⟨j₀, hj₀⟩ := seq_deficiency_small B hn hU (half_pos hε0)
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 (v / 2) (half_pos hv))
  refine ⟨max j₀ j₁, fun j hj L hL => ?_⟩
  obtain ⟨hpos, hdef⟩ := hj₀ j (le_of_max_le_left hj)
  have hup := logb_minorCountOfSize_le (B j) hpos hL
  have hlo := logb_minorCountOfSize_ge (hB j) hpos hL hε0 hε4 (hdef L hL)
  have he := hj₁ j (le_of_max_le_right hj)
  rw [abs_le]
  constructor <;> linarith

theorem seq_minor_exponent_tendsto (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) (K j))
    (hB : ∀ j, IsUnit (B j)) (hn : Tendsto n atTop atTop)
    (hU : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      uniformAvg ⌊a * (n j : ℝ)⌋₊ ⌊a * (n j : ℝ)⌋₊
        (fun I J => |(subRank (B j) I J : ℝ) / (n j : ℝ) - min a a|) ≤ ε)
    {L : ℕ → ℕ} (hL : ∀ j, L j ≤ n j) {a : ℝ}
    (ha : Tendsto (fun j : ℕ => (L j : ℝ) / (n j : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun j : ℕ => logb 2 (minorCountOfSize (B j) (L j)) / (n j : ℝ)) atTop
      (𝓝 (2 * binEntropy a / log 2)) := by
  have hg : Tendsto (fun j : ℕ => 2 * binEntropy ((L j : ℝ) / (n j : ℝ)) / log 2) atTop
      (𝓝 (2 * binEntropy a / log 2)) :=
    (((binEntropy_continuous.tendsto a).comp ha).const_mul 2).div_const _
  have hdiff : Tendsto (fun j : ℕ => logb 2 (minorCountOfSize (B j) (L j)) / (n j : ℝ) -
      2 * binEntropy ((L j : ℝ) / (n j : ℝ)) / log 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := seq_minor_exponent_uniform B hB hn hU (half_pos hε)
    refine ⟨j₀, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hj₀ j hj (L j) (hL j)) (half_lt_self hε)
  have h := hdiff.add hg
  rw [zero_add] at h
  refine h.congr fun j => ?_
  ring

theorem seq_nonsingular_fraction (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) (K j))
    (hB : ∀ j, IsUnit (B j)) (hn : Tendsto n atTop atTop)
    (hU : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      uniformAvg ⌊a * (n j : ℝ)⌋₊ ⌊a * (n j : ℝ)⌋₊
        (fun I J => |(subRank (B j) I J : ℝ) / (n j : ℝ) - min a a|) ≤ ε)
    {v : ℝ} (hv : 0 < v) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ L : ℕ, L ≤ n j →
      (2 : ℝ) ^ (-(v * (n j : ℝ))) ≤
          (minorCountOfSize (B j) L : ℝ) / (((n j).choose L : ℕ) : ℝ) ^ 2 ∧
        (minorCountOfSize (B j) L : ℝ) / (((n j).choose L : ℕ) : ℝ) ^ 2 ≤ 1 := by
  classical
  have hN : Tendsto (fun j : ℕ => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨ε, hε0, hε4, hHε⟩ := exists_binEntropy_small (half_pos hv)
  obtain ⟨j₀, hj₀⟩ := seq_deficiency_small B hn hU (half_pos hε0)
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hN (2 / v))
  refine ⟨max j₀ j₁, fun j hj L hL => ?_⟩
  obtain ⟨hpos, hdef⟩ := hj₀ j (le_of_max_le_left hj)
  have hNj : (0 : ℝ) < n j := Nat.cast_pos.mpr hpos
  have hC : (0 : ℝ) < (((n j).choose L : ℕ) : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hL)) 2
  constructor
  · have hm := minorCountOfSize_ge (hB j) hpos hL hε0 hε4 le_rfl (hdef L hL)
    have hvN : 2 ≤ (n j : ℝ) * v := (div_le_iff₀ hv).mp (hj₁ j (le_of_max_le_right hj))
    have hH : binEntropy (2 * ε) ≤ v / 2 * log 2 := ((div_lt_iff₀ hlog2).mp hHε).le
    have h1 : (n j : ℝ) * binEntropy (2 * ε) ≤ (n j : ℝ) * (v / 2 * log 2) :=
      mul_le_mul_of_nonneg_left hH hNj.le
    have h2 : log 2 * 2 ≤ log 2 * ((n j : ℝ) * v) := mul_le_mul_of_nonneg_left hvN hlog2.le
    have e : 1 / (2 * exp ((n j : ℝ) * binEntropy (2 * ε))) =
        exp (-(log 2 + (n j : ℝ) * binEntropy (2 * ε))) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log two_pos, one_div]
    calc (2 : ℝ) ^ (-(v * (n j : ℝ)))
        ≤ 1 / (2 * exp ((n j : ℝ) * binEntropy (2 * ε))) := by
          rw [e, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
          linarith
      _ ≤ (minorCountOfSize (B j) L : ℝ) / (((n j).choose L : ℕ) : ℝ) ^ 2 := by
          rw [le_div_iff₀ hC]
          calc 1 / (2 * exp ((n j : ℝ) * binEntropy (2 * ε))) *
                (((n j).choose L : ℕ) : ℝ) ^ 2 =
              (((n j).choose L : ℕ) : ℝ) ^ 2 /
                (2 * exp ((n j : ℝ) * binEntropy (2 * ε))) := by ring
            _ ≤ _ := hm
  · rw [div_le_one hC]
    exact_mod_cast minorCountOfSize_le (B j) L

theorem seq_half_ratio (hn : Tendsto n atTop atTop) :
    Tendsto (fun j : ℕ => ((n j / 2 : ℕ) : ℝ) / (n j : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hN : Tendsto (fun j : ℕ => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlow : Tendsto (fun j : ℕ => 1 / 2 - ((n j : ℝ))⁻¹ / 2) atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_inv_atTop_zero.comp hN).div_const (2 : ℝ)
    have h' := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop _).sub h
    rw [zero_div, sub_zero] at h'
    exact h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have hNj : (0 : ℝ) < n j := Nat.cast_pos.mpr (by omega)
    have h2 : (n j : ℝ) ≤ 2 * ((n j / 2 : ℕ) : ℝ) + 1 := by
      have : n j ≤ 2 * (n j / 2) + 1 := by omega
      exact_mod_cast this
    have e : ((n j : ℝ))⁻¹ / 2 * (n j : ℝ) = 1 / 2 := by
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hNj.ne']
    rw [le_div_iff₀ hNj, sub_mul, e]
    linarith
  · filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have hNj : (0 : ℝ) < n j := Nat.cast_pos.mpr (by omega)
    have h2 : 2 * ((n j / 2 : ℕ) : ℝ) ≤ (n j : ℝ) := by
      have : 2 * (n j / 2) ≤ n j := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hNj]
    linarith

theorem seq_minorCount_exponent (B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) (K j))
    (hB : ∀ j, IsUnit (B j)) (hn : Tendsto n atTop atTop)
    (hU : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      uniformAvg ⌊a * (n j : ℝ)⌋₊ ⌊a * (n j : ℝ)⌋₊
        (fun I J => |(subRank (B j) I J : ℝ) / (n j : ℝ) - min a a|) ≤ ε) :
    Tendsto (fun j : ℕ => logb 2 (minorCount (B j)) / (n j : ℝ)) atTop (𝓝 2) := by
  have hhalf := seq_minor_exponent_tendsto B hB hn hU (L := fun j => n j / 2)
    (fun j => Nat.div_le_self _ _) (seq_half_ratio hn)
  have h2 : 2 * binEntropy (1 / 2) / log 2 = 2 := by
    rw [one_div, binEntropy_two_inv, mul_div_assoc, div_self (log_pos one_lt_two).ne', mul_one]
  rw [h2] at hhalf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhalf tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have hNj : (0 : ℝ) < n j := Nat.cast_pos.mpr (by omega)
    refine div_le_div_of_nonneg_right ?_ hNj.le
    have hm1 : (1 : ℝ) ≤ minorCount (B j) := by
      exact_mod_cast B0034.one_le_minorCount _
    rcases Nat.eq_zero_or_pos (minorCountOfSize (B j) (n j / 2)) with h0 | hpos
    · rw [h0, Nat.cast_zero, logb_zero]
      exact logb_nonneg one_lt_two hm1
    · exact logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos)
        (by exact_mod_cast minorCountOfSize_le_minorCount _ _)
  · filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have hNj : (0 : ℝ) < n j := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hNj]
    have h4 : (minorCount (B j) : ℝ) ≤ (4 : ℝ) ^ (n j) := by
      exact_mod_cast minorCount_le_four_pow _
    have h5 := logb_le_logb_of_le one_lt_two (B0034.minorCount_pos (B j)) h4
    rw [logb_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_self_eq_one one_lt_two] at h5
    push_cast at h5
    linarith

end Seq

end P0024
