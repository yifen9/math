module

public import B0165

@[expose] public section

namespace P0054

open B0165 Finset Real

noncomputable section

theorem cor_small_k :
    ((1 : ℕ) : ℝ) * log (4 / 3) +
        log (∏ i ∈ range 1, (1 - (1 / 2 : ℝ) ^ (i + 1)) / (1 - (1 / 2) ^ (1 + i + 1))) =
      log (8 / 9) ∧ log (8 / 9 : ℝ) < 0 := by
  have hp : ∏ i ∈ range 1, (1 - (1 / 2 : ℝ) ^ (i + 1)) / (1 - (1 / 2) ^ (1 + i + 1)) =
      2 / 3 := by
    rw [prod_range_one]
    norm_num
  refine ⟨?_, log_neg (by norm_num) (by norm_num)⟩
  rw [hp, Nat.cast_one, one_mul, ← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem sample_flats_info_le {k : ℕ} (hk : 1 ≤ k) :
    mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) ≤ 2 * log 2 := by
  have h := deficit_sample hk
  rw [mutualInfo_point_map] at h
  have h14 : log (1 / 4 : ℝ) ≤ log binaryProduct := log_le_log (by norm_num) binaryProduct_ge
  have e : log (1 / 4 : ℝ) = -(2 * log 2) := by
    rw [one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  linarith

theorem sample_deficit_eq {k : ℕ} :
    ingletonDeficit (sampleWeight k) samplePoint sampleMap (sampleFlat id)
        (sampleFlat negateCoins) =
      k * log (4 / 3) - mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) := by
  unfold ingletonDeficit
  rw [condMutualInfo_first_zero, condMutualInfo_second_zero, mutualInfo_point_map]
  ring

theorem cor_simultaneous (k : ℕ) (hk : 1 ≤ k) :
    ∃ (L R Ω S T : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype Ω)
      (E : L → R → Prop) (d₁ d₂ : ℕ) (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S)
      (B : Ω → T),
      IsBiregular E d₁ d₂ ∧ IsLaw μ ∧ IsUniformEdge E μ X Y ∧
      singularValue E 1 ^ 2 / ((max d₁ d₂ : ℕ) : ℝ) = ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1) ∧
      0 < singularValue E 1 ^ 2 / ((max d₁ d₂ : ℕ) : ℝ) ∧
      singularValue E 1 ^ 2 / ((max d₁ d₂ : ℕ) : ℝ) ≤ 1 ∧
      condMutualInfo μ X Y A = 0 ∧ condMutualInfo μ X Y B = 0 ∧
      mutualInfo μ X Y = k * log (4 / 3) ∧
      mutualInfo μ A B ≤ 2 * log 2 ∧
      k * log (4 / 3) - 2 * log 2 ≤ ingletonDeficit μ X Y A B ∧
      ingletonDeficit μ X Y A B ≤ k * log (4 / 3) ∧
      entropy μ (fun ω => (X ω, Y ω, A ω, B ω)) ≤ 9 * k ^ 2 * log 2 := by
  classical
  have h4 : singularValue (ImageIncidence (k := k)) 1 ^ 2 /
      ((max (Fintype.card (AffineLinear k) * 3 ^ k) (3 ^ k) : ℕ) : ℝ) =
        ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1) := by
    rw [Nat.cast_max]
    exact singularValue_ratio_imageIncidence hk
  have hAB := sample_flats_info_le hk
  have hAB0 := mutualInfo_nonneg (isLaw_sampleWeight (k := k)) (sampleFlat (k := k) id)
    (sampleFlat negateCoins)
  have hr := ratio_pos_le_one hk
  refine ⟨AffineSpace k, AffineMaps k, AffineSample k, Finset (AffineSpace k),
    Finset (AffineSpace k), inferInstance, inferInstance, inferInstance, ImageIncidence, _, _,
    sampleWeight k, samplePoint, sampleMap, sampleFlat id, sampleFlat negateCoins,
    isBiregular_imageIncidence, isLaw_sampleWeight, isUniformEdge_sample, h4,
    (by rw [h4]; exact hr.1), (by rw [h4]; exact hr.2), condMutualInfo_first_zero,
    condMutualInfo_second_zero, mutualInfo_point_map,
    hAB, ?_, ?_, entropy_sample_tuple_le hk⟩
  · rw [sample_deficit_eq]
    linarith
  · rw [sample_deficit_eq]
    linarith

theorem cor_simultaneous_failure (ε C D : ℝ) (hε : 0 < ε) :
    ∃ (L R Ω S T : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype Ω)
      (E : L → R → Prop) (d₁ d₂ : ℕ) (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S)
      (B : Ω → T),
      IsBiregular E d₁ d₂ ∧ IsLaw μ ∧ IsUniformEdge E μ X Y ∧ ε ≤ mutualInfo μ X Y ∧
      condMutualInfo μ X Y A = 0 ∧ condMutualInfo μ X Y B = 0 ∧
      0 < singularValue E 1 ^ 2 / ((max d₁ d₂ : ℕ) : ℝ) ∧
      singularValue E 1 ^ 2 / ((max d₁ d₂ : ℕ) : ℝ) ≤ 1 ∧
      log (max 1 (singularValue E 1 ^ 2 / ((max d₁ d₂ : ℕ) : ℝ))) +
          C * log (entropy μ (fun ω => (X ω, Y ω, A ω, B ω))) + D <
        ingletonDeficit μ X Y A B := by
  classical
  set T : ℝ := 16 * |C| + 4 * (8 * |C| + |D| + 2) + 4 + 4 * ε + 1 with hT
  have hT1 : 1 ≤ T := by
    have := abs_nonneg C
    have := abs_nonneg D
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (T ^ 2)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < k := by nlinarith
    exact_mod_cast this.le
  obtain ⟨L, R, Ω, S, T', _, _, _, E, d₁, d₂, μ, X, Y, A, B, h1, h2, h3, h4, hr1, hr2, h5, h6,
    h7, -, h8, -, h9⟩ := cor_simultaneous k hk1
  refine ⟨L, R, Ω, S, T', inferInstance, inferInstance, inferInstance, E, d₁, d₂, μ, X, Y, A, B,
    h1, h2, h3, ?_, h5, h6, hr1, hr2, ?_⟩
  · have hl : (1 / 4 : ℝ) ≤ log (4 / 3) := by
      have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      have e : (1 : ℝ) - (4 / 3)⁻¹ = 1 / 4 := by norm_num
      linarith
    rw [h7]
    have hTT : T ≤ T ^ 2 := by nlinarith
    have hεT : 4 * ε ≤ T := by linarith [abs_nonneg C, abs_nonneg D]
    have : 4 * ε ≤ k := by linarith
    nlinarith
  · set H := entropy μ (fun ω => (X ω, Y ω, A ω, B ω))
    have hl : (1 / 4 : ℝ) ≤ log (4 / 3) := by
      have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      have e : (1 : ℝ) - (4 / 3)⁻¹ = 1 / 4 := by norm_num
      linarith
    have hkT : T ^ 2 < k := hk
    have hsq : T ≤ √k := by
      rw [show T = √(T ^ 2) by rw [sqrt_sq (by linarith)]]
      exact sqrt_le_sqrt hkT.le
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hsk : √(k : ℝ) * √k = k := mul_self_sqrt hk0
    have hI : (k : ℝ) / 4 ≤ mutualInfo μ X Y := by
      rw [h7]
      nlinarith
    have hH1 : 1 ≤ H := by
      have := entropy_le_pair_tuple h2 X Y A B
      have hT4 : 4 ≤ T := by linarith [abs_nonneg C, abs_nonneg D]
      have hTT : T ≤ T ^ 2 := by nlinarith
      have : (4 : ℝ) ≤ k := by linarith
      linarith
    have hH2 : H ≤ 9 * k ^ 2 := by
      have : 0 ≤ (k : ℝ) ^ 2 := by positivity
      have hlog2 : log 2 < 1 := by linarith [log_two_lt_d9]
      nlinarith [log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
    have hlogH : log H ≤ log 9 + 2 * log k := by
      calc log H ≤ log (9 * k ^ 2) := log_le_log (by linarith) hH2
        _ = log 9 + 2 * log k := by
            rw [log_mul (by norm_num) (by positivity), log_pow]
            push_cast
            ring
    have hlog9 : log 9 ≤ 8 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
      linarith
    have hlogk : log k ≤ 2 * √k := by
      have := log_le_rpow_div hk0 (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← sqrt_eq_rpow] at this
      linarith
    have hCH : C * log H ≤ |C| * (8 + 4 * √k) := by
      calc C * log H ≤ |C| * log H := mul_le_mul_of_nonneg_right (le_abs_self C)
            (log_nonneg hH1)
        _ ≤ |C| * (8 + 4 * √k) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    have hmax : log (max 1 (singularValue E 1 ^ 2 / ((max d₁ d₂ : ℕ) : ℝ))) = 0 := by
      rw [max_eq_left hr2, log_one]
    rw [hmax]
    have hD : D ≤ |D| := le_abs_self D
    have hC0 : 0 ≤ |C| := abs_nonneg C
    have hD0 : 0 ≤ |D| := abs_nonneg D
    have hs1 : 1 ≤ √(k : ℝ) := le_trans hT1 hsq
    have key : |C| * (8 + 4 * √k) + D + 2 < (k : ℝ) * log (4 / 3) := by
      have : (k : ℝ) / 4 ≤ k * log (4 / 3) := by nlinarith
      nlinarith
    have hl2 : 2 * log 2 ≤ 2 := by linarith [log_two_lt_d9]
    linarith

end

end P0054
