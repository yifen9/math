module

public import B0165
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace P0054

open B0165 Finset Real

noncomputable section

variable {k : ℕ}

theorem cor_flats_info_product (hk : 1 ≤ k) :
    mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) ≤ -log binaryProduct := by
  have h := deficit_sample hk
  rw [mutualInfo_point_map] at h
  linarith

theorem line_coin_unique : ∀ (p : TriplePoint) (b b' : Bool),
    (∀ u, OnPlaneLine p.1 b u ↔ OnPlaneLine p.1 b' u) → b = b' := by
  decide

theorem affineApply_injective (y : AffineMaps k) : Function.Injective (affineApply y) :=
  fun _ _ h => y.1.injective (add_right_cancel h)

theorem sample_tuple_injective :
    Function.Injective (fun ω : AffineSample k =>
      (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω)) := by
  rintro ⟨f, b, τ, c⟩ ⟨f', b', τ', c'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hX, hY, hA, -⟩ := h
  simp only [sampleMap, Prod.mk.injEq] at hY
  obtain ⟨rfl, rfl⟩ := hY
  have hτ : τ = τ' := by
    apply basePoint_injective
    simp only [samplePoint, affineApply] at hX
    exact f.injective (add_right_cancel hX)
  subst hτ
  have hP : planeFlat τ c = planeFlat τ c' := by
    rw [sampleFlat_eq, sampleFlat_eq] at hA
    simp only [sampleMap, id] at hA
    exact image_injective (affineApply_injective _) hA
  have hc : c = c' := by
    funext j
    exact line_coin_unique (τ j) (c j) (c' j) ((planeFlat_eq_iff τ τ c c').1 hP j)
  rw [hc]

theorem generalLinearCount_pos : 0 < generalLinearCount k :=
  prod_pos fun i _ => two_pow_sub_pos i.isLt

theorem cor_sample_entropy :
    entropy (sampleWeight k)
        (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω)) =
      log (Fintype.card (AffineSample k)) ∧
    entropy (sampleWeight k)
        (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω)) =
      log (generalLinearCount k) + k * log 24 := by
  have hinj := sample_tuple_injective (k := k)
  have hlaw : ∀ ω, 0 < sampleWeight k ω →
      law (sampleWeight k)
          (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω))
          (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω) =
        1 / Fintype.card (AffineSample k) := by
    intro ω _
    calc _ = ∑ ω' ∈ {ω}, sampleWeight k ω' := by
          unfold law
          congr 1
          ext ω'
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact hinj.eq_iff
      _ = 1 / Fintype.card (AffineSample k) := by
          rw [sum_singleton]
          rfl
  have h1 := entropy_eq_of_law_eq isLaw_sampleWeight _ _ hlaw
  rw [one_div, log_inv, neg_neg] at h1
  refine ⟨h1, ?_⟩
  rw [h1, card_affineSample, card_affineLinear_eq, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow,
    log_mul generalLinearCount_pos.ne' (by positivity), log_pow]
  norm_num

theorem generalLinearCount_one : generalLinearCount 1 = 6 := by
  show ∏ i : Fin 2, ((2 : ℝ) ^ (1 + 1) - 2 ^ (i : ℕ)) = 6
  rw [Fin.prod_univ_two]
  norm_num

theorem cor_sample_entropy_bounds :
    entropy (sampleWeight 1)
        (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω)) =
      logb 2 144 * log 2 ∧
    (1 ≤ k → entropy (sampleWeight k)
        (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω)) ≤
      logb 2 144 * k ^ 2 * log 2) ∧
    (2 ≤ k → entropy (sampleWeight k)
        (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω)) ≤
      (4 + logb 2 24 / 2) * k ^ 2 * log 2) := by
  have hl2 : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have e144 : logb 2 144 * log 2 = log 144 := by
    rw [logb, div_mul_cancel₀ _ hl2]
  have e24 : logb 2 24 * log 2 = log 24 := by
    rw [logb, div_mul_cancel₀ _ hl2]
  have h144 : log 144 = 4 * log 2 + log 9 := by
    rw [show (144 : ℝ) = 2 ^ 4 * 9 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have h81 : log 24 ≤ 2 * log 9 := by
    have e81 : 2 * log 9 = log 81 := by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, log_pow]
      norm_num
    rw [e81]
    exact log_le_log (by norm_num) (by norm_num)
  have h9 : 0 ≤ log 9 := log_nonneg (by norm_num)
  have h24 : 0 ≤ log 24 := log_nonneg (by norm_num)
  have e6 : log (6 : ℝ) + log 24 = log 144 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have hG : ∀ m : ℕ, log (generalLinearCount m) ≤ 4 * (m : ℝ) ^ 2 * log 2 := by
    intro m
    refine (log_le_log generalLinearCount_pos generalLinearCount_le).trans ?_
    rw [log_pow]
    push_cast
    exact le_of_eq (by ring)
  refine ⟨?_, fun hk => ?_, fun hk => ?_⟩
  · rw [(cor_sample_entropy (k := 1)).2, generalLinearCount_one, Nat.cast_one, one_mul, e144]
    exact e6
  · rw [(cor_sample_entropy (k := k)).2]
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hk' : k = 1 := by omega
      subst hk'
      rw [generalLinearCount_one, Nat.cast_one, one_pow, mul_one, one_mul, e144]
      exact e6.le
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hge
      have := hG k
      have a1 : (k : ℝ) * log 24 ≤ k * (2 * log 9) :=
        mul_le_mul_of_nonneg_left h81 (by linarith)
      have a2 : (2 : ℝ) * k ≤ (k : ℝ) ^ 2 := by nlinarith
      have a3 : (2 : ℝ) * k * log 9 ≤ (k : ℝ) ^ 2 * log 9 := mul_le_mul_of_nonneg_right a2 h9
      have e : logb 2 144 * (k : ℝ) ^ 2 * log 2 = (k : ℝ) ^ 2 * log 144 := by
        rw [mul_right_comm, e144, mul_comm]
      rw [e, h144]
      linarith
  · rw [(cor_sample_entropy (k := k)).2]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have := hG k
    have a2 : (k : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by nlinarith
    have h3 : (k : ℝ) * log 24 ≤ (k : ℝ) ^ 2 / 2 * log 24 := mul_le_mul_of_nonneg_right a2 h24
    have e : (4 + logb 2 24 / 2) * (k : ℝ) ^ 2 * log 2 =
        4 * (k : ℝ) ^ 2 * log 2 + (k : ℝ) ^ 2 / 2 * (logb 2 24 * log 2) := by ring
    rw [e, e24]
    linarith

end

end P0054
