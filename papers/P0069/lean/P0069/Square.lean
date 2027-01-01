module

public import P0069.Radius

public section

namespace P0069

open B0189 B0189.Statements Matrix

theorem cor_transfer {G : Graph} (hG : 0 < G.n) {b K : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hK : ∀ (m r : ℕ) (P : Fin G.n → Matrix (Fin m) (Fin m) ℂ), 0 < r →
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) →
      (∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ 4 * b ^ 2) →
      K ≤ (m : ℝ) / r)
    {a : ℝ} (ha : 1 < a) : K * (b ^ 2) ^ (a - 1)⁻¹ ≤ petzRenyiRadius a G := by
  have hq : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
  have hβ : 0 < (b ^ 2) ^ (a - 1)⁻¹ := by positivity
  rw [petzRenyiRadius_eq_sInf_powerTraceValues ha]
  apply le_csInf (powerTraceValues_nonempty hq G.refl)
  intro c hc
  by_contra! h
  obtain ⟨C, h₁, h₂⟩ := exists_between ((div_lt_iff₀ hβ).mpr h)
  obtain ⟨m, r, P, hr, hp, hm, ho⟩ := exists_projections_of_powerTraceValues_sq
    hG hq hb hb' hc ((div_lt_iff₀ hβ).mp h₁)
  exact h₂.not_ge ((hK m r P hr hp ho).trans hm)

theorem cor_strictPowers (G : Graph) (h2 : petzRenyiRadius 2 G ≤ 215940 / 899)
    (hT : 14172 / 59 ≤ complementTracialRank G)
    (hs : ∀ a : ℝ, 2429911 ≤ a → 215940 / 899 < petzRenyiRadius a G) :
    petzRenyiRadius 2 G < complementTracialRank G ∧
    complementTracialRank G ≤ complementApproximateProjectiveRank G ∧
    complementApproximateProjectiveRank G ≤ complementProjectiveRank G ∧
    (∀ a : ℝ, 2429911 ≤ a → ∀ k : ℕ, 0 < k →
      petzRenyiRadius 2 (strongPower G k) ≤ (215940 / 899) ^ k ∧
      (215940 / 899 : ℝ) ^ k < petzRenyiRadius a (strongPower G k)) ∧
    ∀ a : ℝ, 2429911 ≤ a → petzRenyiRadius 2 ≠ petzRenyiRadius a := by
  have hb := thm_radiusLimits.2.2.1
  refine ⟨h2.trans_lt ((by norm_num : (215940 : ℝ) / 899 < 14172 / 59).trans_le hT),
    hb.2.1 G, hb.2.2 G, fun a ha k hk => ?_, fun a ha he => ?_⟩
  · rw [spectralPoint_strongPower (thm_radiusLimits.1 2 le_rfl),
      spectralPoint_strongPower (thm_radiusLimits.1 a (by linarith))]
    exact ⟨pow_le_pow_left₀ (petzRenyiRadius_nonneg 2 G) h2 k,
      pow_lt_pow_left₀ (hs a ha) (by norm_num) hk.ne'⟩
  · have h3 := congrFun he G
    linarith [hs a ha]

theorem cor_relativeBound (G : Graph)
    (h : ∀ a : ℝ, 1 < a → (1 - 32 / (a - 1)) * 14172 / (59 + 1 / 1000000) ≤ petzRenyiRadius a G)
    {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 1 + 32 / δ ≤ a) :
    (1 - δ) * (14172 / (59 + 1 / 1000000)) ≤ petzRenyiRadius a G := by
  have h0 : 0 < 32 / δ := div_pos (by norm_num) hδ
  have h1 : 0 < a - 1 := by linarith
  have h3 : 32 ≤ (a - 1) * δ := (div_le_iff₀ hδ).mp (by linarith)
  have h4 : 32 / (a - 1) ≤ δ := by
    rw [div_le_iff₀ h1]
    linarith
  calc (1 - δ) * (14172 / (59 + 1 / 1000000))
      ≤ (1 - 32 / (a - 1)) * (14172 / (59 + 1 / 1000000)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    _ = (1 - 32 / (a - 1)) * 14172 / (59 + 1 / 1000000) := by ring
    _ ≤ petzRenyiRadius a G := h a (by linarith)

theorem cor_square : ∃ F : Graph, IsMagicSquareGraph F ∧ F.n = 1440 ∧
    petzRenyiRadius 2 F ≤ 215940 / 899 ∧ (215940 : ℝ) / 899 < 14172 / 59 ∧
    14172 / 59 ≤ complementTracialRank F ∧
    (∀ a : ℝ, 1 < a →
      (1 - 32 / (a - 1)) * 14172 / (59 + 1 / 1000000) ≤ petzRenyiRadius a F) ∧
    (∀ a : ℝ, 1 < a →
      14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ ≤ petzRenyiRadius a F) ∧
    (∀ (m r : ℕ) (P : Fin F.n → Matrix (Fin m) (Fin m) ℂ), 0 < r →
      (∀ i, IsStarProjection (P i) ∧ (P i).rank = r) →
      (∀ i j, ¬ F.rel i j → ‖toEuclideanCLM (𝕜 := ℂ) (P i * P j)‖ ≤ 4 * (1 / 8500000) ^ 2) →
      14172 / (59 + 1 / 1000000) ≤ (m : ℝ) / r) ∧
    (∀ a : ℝ, 2429911 ≤ a → 215940 / 899 < petzRenyiRadius a F) ∧
    (∀ a : ℝ, 32000001 ≤ a →
      (1 - 1 / 1000000) * 14172 / (59 + 1 / 1000000) ≤ petzRenyiRadius a F ∧
      215940 / 899 < petzRenyiRadius a F) ∧
    petzRenyiRadius 2 F < complementTracialRank F ∧
    complementTracialRank F ≤ complementApproximateProjectiveRank F ∧
    complementApproximateProjectiveRank F ≤ complementProjectiveRank F ∧
    (∀ a : ℝ, 2429911 ≤ a → ∀ k : ℕ, 0 < k →
      petzRenyiRadius 2 (strongPower F k) ≤ (215940 / 899) ^ k ∧
      (215940 / 899 : ℝ) ^ k < petzRenyiRadius a (strongPower F k)) ∧
    (∀ a : ℝ, 2429911 ≤ a → petzRenyiRadius 2 ≠ petzRenyiRadius a) ∧
    ∀ δ : ℝ, 0 < δ → ∀ a : ℝ, 1 + 32 / δ ≤ a →
      (1 - δ) * (14172 / (59 + 1 / 1000000)) ≤ petzRenyiRadius a F := by
  obtain ⟨F, hF, hn, h2, hUL, hT, hlin, hpow, hpack, hs, hl⟩ := thm_petzSeparation
  obtain ⟨k1, k2, k3, k4, k5⟩ := cor_strictPowers F h2 hT hs
  exact ⟨F, hF, hn, h2, hUL, hT, hlin, hpow, hpack, hs, hl, k1, k2, k3, k4, k5,
    fun _ hδ _ ha => cor_relativeBound F hlin hδ ha⟩

theorem thm_square : ∃ F : Graph, IsMagicSquareGraph F ∧ F.n = 1440 ∧
    (petzRenyiRadius 2 F ≤ 215940 / 899 ∧ (215940 : ℝ) / 899 < 14172 / 59 ∧
      14172 / 59 ≤ complementTracialRank F) ∧
    (∀ a : ℝ, 1 < a →
      14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ ≤ petzRenyiRadius a F ∧
      (1 - 32 / (a - 1)) * (14172 / (59 + 1 / 1000000)) ≤ petzRenyiRadius a F) ∧
    (∀ (m r : ℕ) (P : Fin F.n → Matrix (Fin m) (Fin m) ℂ), 0 < r →
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) →
      (∀ v w, ¬ F.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ 4 * (1 / 8500000) ^ 2) →
      14172 / (59 + 1 / 1000000) ≤ (m : ℝ) / r) ∧
    ∀ a : ℝ, 2429911 ≤ a → 215940 / 899 < petzRenyiRadius a F := by
  obtain ⟨F, hF, hn, h2, hUL, hT, hlin, hpow, hpack, hs, -⟩ := thm_petzSeparation
  refine ⟨F, hF, hn, ⟨h2, hUL, hT⟩, fun a ha => ⟨hpow a ha, ?_⟩, hpack, hs⟩
  rw [← mul_div_assoc]
  exact hlin a ha

theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rwa [abs_neg, abs_of_nonneg hx]) 3
  rw [abs_neg, abs_of_nonneg hx, sub_neg_eq_add, abs_le] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith [h.2]

theorem le_log_one_add {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    x - x ^ 2 / 2 - x ^ 3 / (1 - x) ≤ Real.log (1 + x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rwa [abs_neg, abs_of_nonneg hx]) 2
  rw [abs_neg, abs_of_nonneg hx, sub_neg_eq_add, abs_le] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith [h.1]

theorem log_bound_lt : Real.log 8500000 < 15.9555768 := by
  have hu := log_one_add_le (x := 3481 / 262144) (by norm_num) (by norm_num)
  have hr : (3481 / 262144 : ℝ) - (3481 / 262144) ^ 2 / 2 + (3481 / 262144) ^ 3 / 3 +
      (3481 / 262144) ^ 4 / (1 - 3481 / 262144) ≤ 0.0131916078 := by norm_num
  have e : Real.log 8500000 = 23 * Real.log 2 + Real.log (1 + 3481 / 262144) := by
    rw [show (8500000 : ℝ) = 2 ^ 23 * (1 + 3481 / 262144) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  linarith [Real.log_two_lt_d9, hu.trans hr]

theorem log_bound_pos : 0 < Real.log 8500000 := Real.log_pos (by norm_num)

theorem log_square_overlap :
    Real.log ((1 / 8500000 : ℝ) ^ 2) = -(2 * Real.log 8500000) := by
  rw [Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

theorem overlap_rpow_eq {a : ℝ} :
    ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ = Real.exp (-(2 * Real.log 8500000 / (a - 1))) := by
  rw [Real.rpow_def_of_pos (by norm_num), log_square_overlap]
  congr 1
  ring

theorem cor_logLinear (G : Graph)
    (h : ∀ a : ℝ, 1 < a →
      14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ ≤ petzRenyiRadius a G) :
    (∀ a : ℝ, 1 < a → (1 - 2 * Real.log 8500000 / (a - 1)) * (14172 / (59 + 1 / 1000000)) ≤
      petzRenyiRadius a G) ∧
    ∀ δ : ℝ, 0 < δ → ∀ a : ℝ, 1 + 2 * Real.log 8500000 / δ ≤ a →
      (1 - δ) * (14172 / (59 + 1 / 1000000)) ≤ petzRenyiRadius a G := by
  have hB : (0 : ℝ) < 14172 / (59 + 1 / 1000000) := by norm_num
  have hK := log_bound_pos
  have hlin : ∀ a : ℝ, 1 < a → (1 - 2 * Real.log 8500000 / (a - 1)) *
      (14172 / (59 + 1 / 1000000)) ≤ petzRenyiRadius a G := by
    intro a ha
    calc (1 - 2 * Real.log 8500000 / (a - 1)) * (14172 / (59 + 1 / 1000000))
        ≤ Real.exp (-(2 * Real.log 8500000 / (a - 1))) * (14172 / (59 + 1 / 1000000)) :=
          mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (-(2 * Real.log 8500000 / (a - 1)))]) hB.le
      _ = 14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ := by
          rw [overlap_rpow_eq, mul_comm]
      _ ≤ petzRenyiRadius a G := h a ha
  refine ⟨hlin, fun δ hδ a ha => ?_⟩
  have h0 : 0 < 2 * Real.log 8500000 / δ := div_pos (by linarith) hδ
  have h1 : 0 < a - 1 := by linarith
  have h3 : 2 * Real.log 8500000 ≤ (a - 1) * δ := (div_le_iff₀ hδ).mp (by linarith)
  have h4 : 2 * Real.log 8500000 / (a - 1) ≤ δ := by
    rw [div_le_iff₀ h1]
    linarith
  calc (1 - δ) * (14172 / (59 + 1 / 1000000))
      ≤ (1 - 2 * Real.log 8500000 / (a - 1)) * (14172 / (59 + 1 / 1000000)) :=
        mul_le_mul_of_nonneg_right (by linarith) hB.le
    _ ≤ petzRenyiRadius a G := hlin a (by linarith)

theorem cor_logStrict (G : Graph)
    (h : ∀ a : ℝ, 1 < a →
      14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ ≤ petzRenyiRadius a G) :
    ∀ a : ℝ, 2423149 ≤ a → 215940 / 899 < petzRenyiRadius a G := by
  intro a ha
  refine lt_of_lt_of_le ?_ (h a (by linarith))
  rw [overlap_rpow_eq]
  have h1 : 0 < a - 1 := by linarith
  have hK := log_bound_lt
  have hx := le_log_one_add (x := 2796401 / 212341003599) (by norm_num) (by norm_num)
  have hr : (1.31693e-5 : ℝ) ≤ 2796401 / 212341003599 - (2796401 / 212341003599) ^ 2 / 2 -
      (2796401 / 212341003599) ^ 3 / (1 - 2796401 / 212341003599) := by norm_num
  have hlx := hr.trans hx
  have ht : 2 * Real.log 8500000 / (a - 1) ≤ 2 * 15.9555768 / 2423148 := by
    rw [div_le_iff₀ h1]
    linarith
  have hl : Real.log (215940 / 899 / (14172 / (59 + 1 / 1000000))) =
      -Real.log (1 + 2796401 / 212341003599) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  have hlt : Real.log (215940 / 899 / (14172 / (59 + 1 / 1000000))) <
      -(2 * Real.log 8500000 / (a - 1)) := by
    rw [hl]
    linarith [show (2 * 15.9555768 / 2423148 : ℝ) < 1.31693e-5 by norm_num]
  have hB : (0 : ℝ) < 14172 / (59 + 1 / 1000000) := by norm_num
  have he := (Real.log_lt_iff_lt_exp (by norm_num)).mp hlt
  rw [div_lt_iff₀ hB, mul_comm] at he
  exact he

theorem cor_strictPowersFrom (G : Graph) {N : ℝ} (hN : 2 ≤ N)
    (h2 : petzRenyiRadius 2 G ≤ 215940 / 899) (hT : 14172 / 59 ≤ complementTracialRank G)
    (hs : ∀ a : ℝ, N ≤ a → 215940 / 899 < petzRenyiRadius a G) :
    petzRenyiRadius 2 G < complementTracialRank G ∧
    complementTracialRank G ≤ complementApproximateProjectiveRank G ∧
    complementApproximateProjectiveRank G ≤ complementProjectiveRank G ∧
    (∀ a : ℝ, N ≤ a → ∀ k : ℕ, 0 < k →
      petzRenyiRadius 2 (strongPower G k) ≤ (215940 / 899) ^ k ∧
      (215940 / 899 : ℝ) ^ k < petzRenyiRadius a (strongPower G k)) ∧
    ∀ a : ℝ, N ≤ a → petzRenyiRadius 2 ≠ petzRenyiRadius a := by
  have hb := thm_radiusLimits.2.2.1
  refine ⟨h2.trans_lt ((by norm_num : (215940 : ℝ) / 899 < 14172 / 59).trans_le hT),
    hb.2.1 G, hb.2.2 G, fun a ha k hk => ?_, fun a ha he => ?_⟩
  · rw [spectralPoint_strongPower (thm_radiusLimits.1 2 le_rfl),
      spectralPoint_strongPower (thm_radiusLimits.1 a (by linarith))]
    exact ⟨pow_le_pow_left₀ (petzRenyiRadius_nonneg 2 G) h2 k,
      pow_lt_pow_left₀ (hs a ha) (by norm_num) hk.ne'⟩
  · have h3 := congrFun he G
    linarith [hs a ha]

theorem cor_squareLog : ∃ F : Graph, IsMagicSquareGraph F ∧ F.n = 1440 ∧
    (petzRenyiRadius 2 F ≤ 215940 / 899 ∧ (215940 : ℝ) / 899 < 14172 / 59 ∧
      14172 / 59 ≤ complementTracialRank F) ∧
    (∀ a : ℝ, 1 < a →
      14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ ≤ petzRenyiRadius a F ∧
      (1 - 32 / (a - 1)) * (14172 / (59 + 1 / 1000000)) ≤ petzRenyiRadius a F) ∧
    (∀ (m r : ℕ) (P : Fin F.n → Matrix (Fin m) (Fin m) ℂ), 0 < r →
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) →
      (∀ v w, ¬ F.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ 4 * (1 / 8500000) ^ 2) →
      14172 / (59 + 1 / 1000000) ≤ (m : ℝ) / r) ∧
    (∀ a : ℝ, 2429911 ≤ a → 215940 / 899 < petzRenyiRadius a F) ∧
    (∀ a : ℝ, 1 < a → (1 - 2 * Real.log 8500000 / (a - 1)) * (14172 / (59 + 1 / 1000000)) ≤
      petzRenyiRadius a F) ∧
    (∀ δ : ℝ, 0 < δ → ∀ a : ℝ, 1 + 2 * Real.log 8500000 / δ ≤ a →
      (1 - δ) * (14172 / (59 + 1 / 1000000)) ≤ petzRenyiRadius a F) ∧
    (∀ a : ℝ, 2423149 ≤ a → 215940 / 899 < petzRenyiRadius a F) ∧
    petzRenyiRadius 2 F < complementTracialRank F ∧
    complementTracialRank F ≤ complementApproximateProjectiveRank F ∧
    complementApproximateProjectiveRank F ≤ complementProjectiveRank F ∧
    (∀ a : ℝ, 2423149 ≤ a → ∀ k : ℕ, 0 < k →
      petzRenyiRadius 2 (strongPower F k) ≤ (215940 / 899) ^ k ∧
      (215940 / 899 : ℝ) ^ k < petzRenyiRadius a (strongPower F k)) ∧
    ∀ a : ℝ, 2423149 ≤ a → petzRenyiRadius 2 ≠ petzRenyiRadius a := by
  obtain ⟨F, hF, hn, ⟨h2, hUL, hT⟩, hlow, hpack, hs⟩ := thm_square
  have hpow : ∀ a : ℝ, 1 < a →
      14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ ≤ petzRenyiRadius a F :=
    fun a ha => (hlow a ha).1
  obtain ⟨l1, l2⟩ := cor_logLinear F hpow
  have l3 := cor_logStrict F hpow
  obtain ⟨k1, k2, k3, k4, k5⟩ := cor_strictPowersFrom F (by norm_num) h2 hT l3
  exact ⟨F, hF, hn, ⟨h2, hUL, hT⟩, hlow, hpack, hs, l1, l2, l3, k1, k2, k3, k4, k5⟩

end P0069
