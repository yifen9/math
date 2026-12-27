module

public import P0049.Clock

@[expose] public section

namespace P0049

open B0155 Matrix Finset SimpleGraph

noncomputable section

theorem half_log_three_le_half_log_nine_halves : Real.log 3 / 2 ≤ Real.log (9 / 2) / 2 := by
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 9 / 2)
  linarith

theorem cor_quarter_values :
    worstCaseDistance (generator (interchangeRates 4 cycleFourRates))
        (Real.log (9 / 2) / 2) = 4822 / 19683 ∧
    worstCaseDistance (generator (independentWalksRates 4 cycleFourRates))
        (Real.log (9 / 2) / 2) = 11040409 / 43046721 := by
  obtain ⟨h1, h2⟩ := thm_cycle_closed _ half_log_three_le_half_log_nine_halves
  rw [h1, h2, exp_neg_two_mul_half_log_eq (by norm_num)]
  norm_num

theorem cor_quarter_cycle :
    mixingTime (generator (independentWalksRates 3 cycleFourRates)) (1 / 4) <
      mixingTime (generator (interchangeRates 3 cycleFourRates)) (1 / 4) ∧
    mixingTime (generator (interchangeRates 3 cycleFourRates)) (1 / 4) =
      mixingTime (generator (interchangeRates 4 cycleFourRates)) (1 / 4) ∧
    mixingTime (generator (interchangeRates 4 cycleFourRates)) (1 / 4) <
      mixingTime (generator (independentWalksRates 4 cycleFourRates)) (1 / 4) := by
  have ht0 : 0 ≤ Real.log (9 / 2) / 2 := half_log_nonneg (by norm_num)
  obtain ⟨hI, hW⟩ := cor_quarter_values
  refine ⟨thm_cycle_three_mixing _ (by norm_num) (by norm_num),
    mixingTime_interchange_restrictLast 3 cycleFourRates _, ?_⟩
  have hle : mixingTime (generator (interchangeRates 4 cycleFourRates)) (1 / 4) ≤
      Real.log (9 / 2) / 2 := mixingTime_le ht0 (by rw [hI]; norm_num)
  refine hle.trans_lt (not_le.1 fun hge => ?_)
  have hrev : IsReversibleRates (independentWalksRates 4 cycleFourRates) :=
    isReversibleRates_independentWalks_unitRates 4 (cycleGraph 4)
  have hex : ∃ t, 0 ≤ t ∧
      worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t ≤ 1 / 4 := by
    refine ⟨Real.log 10 / 2, half_log_nonneg (by norm_num), ?_⟩
    rw [(thm_cycle_closed _ half_log_three_le_half_log_ten).2,
      exp_neg_two_mul_half_log_eq (by norm_num)]
    norm_num
  have hT := worstCaseDistance_mixingTime_le hrev (by norm_num) hex
  have h := (worstCaseDistance_antitone hrev hge).trans hT
  rw [hW] at h
  norm_num at h

def cycleFourRowQ (z : Fin 4 → Fin 4) : ℚ :=
  (1 + ∑ j : Fin 4, (2 / 7 : ℚ) ^ (j.val + 1) * (cycleFourComponent j z : ℚ)) / 24

def twoLabelRowQ (y : Fin 2 → Fin 4) : ℚ :=
  ∑ g ∈ univ.filter (Function.Injective : (Fin 4 → Fin 4) → Prop),
    if g 0 = y 0 ∧ g 1 = y 1 then cycleFourRowQ g else 0

theorem twoLabelRowQ_value :
    (∑ y ∈ univ.filter (Function.Injective : (Fin 2 → Fin 4) → Prop),
      |twoLabelRowQ y - 1 / 12|) / 2 = 286 / 1029 := by
  decide +kernel

theorem walkTwoQ_value :
    (∑ y : Fin 2 → Fin 4, |(9 / 7 : ℚ) ^ (∑ ν, cycleFourAgreement (y ν)) *
      (5 / 7 : ℚ) ^ (∑ ν, cycleFourDisagreement (y ν)) - 1|) / (2 * 4 ^ 2) = 571 / 2401 := by
  decide +kernel

theorem cycleFourEigenvalue_eq : ∀ j : Fin 4, cycleFourEigenvalue j = 2 * ((j.val : ℤ) + 1) := by
  decide +kernel

theorem card_embedding_two_four : Fintype.card (Fin 2 ↪ Fin 4) = 12 := by
  rw [Fintype.card_embedding_eq]
  rfl

theorem restrictEmbedding_eq_iff (z : Fin 4 ↪ Fin 4) (y : Fin 2 ↪ Fin 4) :
    restrictEmbedding (by norm_num : 2 ≤ 4) z = y ↔ z 0 = y 0 ∧ z 1 = y 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    refine DFunLike.ext _ _ fun i => ?_
    fin_cases i
    · exact h0
    · exact h1

theorem cycleFour_two_walk_value :
    worstCaseDistance (generator (independentWalksRates 2 cycleFourRates))
      (Real.log (7 / 2) / 2) = 571 / 2401 := by
  rw [cycleFour_walk_distance, exp_neg_two_mul_half_log_eq (by norm_num),
    show (1 : ℝ) + 1 / (7 / 2) = 9 / 7 by norm_num, show (1 : ℝ) - 1 / (7 / 2) = 5 / 7 by norm_num]
  have h := congrArg (fun q : ℚ => (q : ℝ)) walkTwoQ_value
  push_cast at h ⊢
  linarith

theorem cycleFour_row_at_half_log (z : Fin 4 ↪ Fin 4) :
    transitionMatrix (generator (interchangeRates 4 cycleFourRates)) (Real.log (7 / 2) / 2)
      (Function.Embedding.refl _) z = (cycleFourRowQ z : ℝ) := by
  have hu : Real.exp (-2 * (Real.log (7 / 2) / 2)) = 2 / 7 := by
    rw [exp_neg_two_mul_half_log_eq (by norm_num)]
    norm_num
  have hexp : ∀ j : Fin 4, Real.exp (-(cycleFourEigenvalue j : ℝ) * (Real.log (7 / 2) / 2)) =
      (2 / 7 : ℝ) ^ (j.val + 1) := by
    intro j
    have hj : (cycleFourEigenvalue j : ℝ) = 2 * ((j.val : ℝ) + 1) := by
      have := congrArg (fun m : ℤ => (m : ℝ)) (cycleFourEigenvalue_eq j)
      push_cast at this
      exact this
    rw [hj, ← hu, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [cycleFour_interchange_row]
  simp only [hexp]
  unfold cycleFourRowQ
  push_cast
  ring

theorem cycleFour_two_label_row_apply (y : Fin 2 ↪ Fin 4) :
    transitionMatrix (generator (interchangeRates 2 cycleFourRates)) (Real.log (7 / 2) / 2)
      (restrictEmbedding (by norm_num : 2 ≤ 4) (Function.Embedding.refl (Fin 4))) y =
      (twoLabelRowQ y : ℝ) := by
  rw [← sum_filter_transitionMatrix
    (generator_interchange_comp_restrictEmbedding (by norm_num : 2 ≤ 4) cycleFourRates)
    (Real.log (7 / 2) / 2) (Function.Embedding.refl _) y, Finset.sum_filter]
  simp only [cycleFour_row_at_half_log, restrictEmbedding_eq_iff]
  have h := sum_embedding_eq_sum_filter_injective
    (fun g : Fin 4 → Fin 4 => if g 0 = y 0 ∧ g 1 = y 1 then (cycleFourRowQ g : ℝ) else 0)
  rw [h, twoLabelRowQ, Rat.cast_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

theorem cycleFour_two_label_row :
    rowDistance (generator (interchangeRates 2 cycleFourRates)) (Real.log (7 / 2) / 2)
      (restrictEmbedding (by norm_num : 2 ≤ 4) (Function.Embedding.refl (Fin 4))) =
      286 / 1029 := by
  unfold rowDistance totalVariation
  rw [card_embedding_two_four]
  simp only [cycleFour_two_label_row_apply]
  have h := sum_embedding_eq_sum_filter_injective
    (fun g : Fin 2 → Fin 4 => |(twoLabelRowQ g : ℝ) - 1 / ((12 : ℕ) : ℝ)|)
  rw [h]
  have hq := congrArg (fun q : ℚ => (q : ℝ)) twoLabelRowQ_value
  push_cast at hq ⊢
  linarith

theorem cor_two_label_quarter :
    rowDistance (generator (interchangeRates 2 cycleFourRates)) (Real.log (7 / 2) / 2)
        (restrictEmbedding (by norm_num : 2 ≤ 4) (Function.Embedding.refl (Fin 4))) =
        286 / 1029 ∧
      worstCaseDistance (generator (independentWalksRates 2 cycleFourRates))
        (Real.log (7 / 2) / 2) = 571 / 2401 ∧
      mixingTime (generator (independentWalksRates 2 cycleFourRates)) (1 / 4) ≤
        Real.log (7 / 2) / 2 ∧
      Real.log (7 / 2) / 2 <
        mixingTime (generator (interchangeRates 2 cycleFourRates)) (1 / 4) := by
  have ht0 : 0 ≤ Real.log (7 / 2) / 2 := half_log_nonneg (by norm_num)
  refine ⟨cycleFour_two_label_row, cycleFour_two_walk_value,
    mixingTime_le ht0 (by rw [cycleFour_two_walk_value]; norm_num), not_le.1 fun hge => ?_⟩
  have hrev := isReversibleRates_interchange_unitRates 2 (cycleGraph 4)
  have hex : ∃ t, 0 ≤ t ∧
      worstCaseDistance (generator (interchangeRates 2 cycleFourRates)) t ≤ 1 / 4 := by
    refine ⟨Real.log 10 / 2, half_log_nonneg (by norm_num),
      (worstCaseDistance_interchange_le (by norm_num : 2 ≤ 4) cycleFourRates _).trans ?_⟩
    rw [(thm_cycle_closed _ half_log_three_le_half_log_ten).1,
      exp_neg_two_mul_half_log_eq (by norm_num)]
    norm_num
  have hT := worstCaseDistance_mixingTime_le hrev (by norm_num) hex
  have h := (worstCaseDistance_antitone hrev hge).trans hT
  have hrow : rowDistance (generator (interchangeRates 2 cycleFourRates)) (Real.log (7 / 2) / 2)
      (restrictEmbedding (by norm_num : 2 ≤ 4) (Function.Embedding.refl (Fin 4))) ≤
      worstCaseDistance (generator (interchangeRates 2 cycleFourRates)) (Real.log (7 / 2) / 2) :=
    totalVariation_le_worstCaseDistance _ _ _
  rw [cycleFour_two_label_row] at hrow
  linarith

end

end P0049
