module

public import P0049.Theorems

@[expose] public section

namespace P0049

open B0155 Matrix Finset SimpleGraph

noncomputable section

theorem cycleFour_interchange_formula_ext {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 79 / 200) :
    (∑ y : Fin 4 ↪ Fin 4, cycleFourDensityTerm u (cycleFourComponents y)) / 48 =
      7 / 6 * u - u ^ 2 / 4 - u ^ 3 / 6 - u ^ 4 / 24 := by
  have hsum : ∑ y : Fin 4 ↪ Fin 4, cycleFourDensityTerm u (cycleFourComponents y) =
      (((univ.filter Function.Injective : Finset (Fin 4 → Fin 4)).val.map
        cycleFourComponents).map (cycleFourDensityTerm u)).sum := by
    rw [sum_embedding_eq_sum_filter_injective
      (fun g : Fin 4 → Fin 4 => cycleFourDensityTerm u (cycleFourComponents g)), Multiset.map_map]
    rfl
  rw [hsum, cycleFourComponents_multiset]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  have h2 := pow_pos hu 2
  have h3 := pow_pos hu 3
  have h4 := pow_pos hu 4
  have e1 : cycleFourDensityTerm u (8, 6, 8, 1) = 8 * u + 6 * u ^ 2 + 8 * u ^ 3 + u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_pos (by positivity)]
    ring
  have e2 : cycleFourDensityTerm u (4, 0, -4, -1) = 4 * u - 4 * u ^ 3 - u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_pos (by nlinarith)]
    ring
  have e3 : cycleFourDensityTerm u (-2, 0, 2, -1) = 2 * u - 2 * u ^ 3 + u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_neg (by nlinarith)]
    ring
  have hf4 : 0 < 2 - 6 * u + 2 * u ^ 2 + u ^ 3 := by
    have hc : 0 ≤ 202159 / 40000 - 479 / 200 * u - u ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 79 / 200 - u) hc]
  have e4 : cycleFourDensityTerm u (2, -6, 2, 1) = 2 * u - 6 * u ^ 2 + 2 * u ^ 3 + u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_pos (by nlinarith [mul_pos hu hf4])]
    ring
  have e5 : cycleFourDensityTerm u (-4, 6, -4, 1) = 4 * u - 6 * u ^ 2 + 4 * u ^ 3 - u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_neg (by nlinarith)]
    ring
  have e6 : cycleFourDensityTerm u (-1, 0, -1, 1) = u + u ^ 3 - u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_neg (by nlinarith)]
    ring
  rw [e1, e2, e3, e4, e5, e6]
  push_cast
  ring

theorem walk_five_three_ext {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 79 / 200) :
    1 < (1 + u) ^ 5 * (1 - u) ^ 3 := by
  have h : (1 + u) ^ 5 * (1 - u) ^ 3 - 1 =
      u * ((2 - 2 * u - 6 * u ^ 2) + u ^ 4 * (6 + 2 * u - 2 * u ^ 2 - u ^ 3)) := by ring
  have hA : 0 < 2 - 2 * u - 6 * u ^ 2 := by nlinarith
  have hB : 0 ≤ u ^ 4 * (6 + 2 * u - 2 * u ^ 2 - u ^ 3) := by
    have : 0 ≤ 6 + 2 * u - 2 * u ^ 2 - u ^ 3 := by nlinarith
    positivity
  nlinarith [mul_pos hu (add_pos_of_pos_of_nonneg hA hB)]

theorem walk_four_two_ext {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 79 / 200) :
    1 < (1 + u) ^ 4 * (1 - u) ^ 2 := by
  have h : (1 + u) ^ 4 * (1 - u) ^ 2 - 1 =
      u * ((2 - u - 4 * u ^ 2 - u ^ 3) + u ^ 4 * (2 + u)) := by ring
  have hA : 0 < 2 - u - 4 * u ^ 2 - u ^ 3 := by nlinarith
  have hB : 0 ≤ u ^ 4 * (2 + u) := by positivity
  nlinarith [mul_pos hu (add_pos_of_pos_of_nonneg hA hB)]

theorem cycleFour_walk_formula_four_ext {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 79 / 200) :
    (∑ y : Fin 4 → Fin 4, walkTerm u
        (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν))) / (2 * 4 ^ 4) =
      (280 * u + 140 * u ^ 2 - 280 * u ^ 3 - 210 * u ^ 4 + 168 * u ^ 5 + 140 * u ^ 6
        - 40 * u ^ 7 - 35 * u ^ 8) / 256 := by
  have hsum : ∑ y : Fin 4 → Fin 4, walkTerm u
        (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν)) =
      (((Finset.univ : Finset (Fin 4 → Fin 4)).val.map
        (fun y => (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν)))).map
          (walkTerm u)).sum := by
    rw [Multiset.map_map]
    rfl
  rw [hsum, cycleFour_walk_multiset_four]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  have hu1 : u ≤ 1 := by linarith
  have p5 := walk_five_three_ext hu hu3
  have p6 := (walk_step hu.le hu1 5 2).trans_lt' p5
  have p7 := (walk_step hu.le hu1 6 1).trans_lt' p6
  have p8 := (walk_step hu.le hu1 7 0).trans_lt' p7
  rw [walkTerm_of_le hu.le hu1 (by norm_num : 0 ≤ 8),
    walkTerm_of_le hu.le hu1 (by norm_num : 1 ≤ 7),
    walkTerm_of_le hu.le hu1 (by norm_num : 2 ≤ 6), walkTerm_of_le hu.le hu1 (by norm_num : 3 ≤ 5),
    walkTerm_of_le hu.le hu1 (by norm_num : 4 ≤ 4), walkTerm_of_one_lt p5, walkTerm_of_one_lt p6,
    walkTerm_of_one_lt p7, walkTerm_of_one_lt p8]
  push_cast
  ring

theorem cycleFour_walk_formula_three_ext {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 79 / 200) :
    (∑ y : Fin 3 → Fin 4, walkTerm u
        (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν))) / (2 * 4 ^ 3) =
      (60 * u + 30 * u ^ 2 - 40 * u ^ 3 - 30 * u ^ 4 + 12 * u ^ 5 + 10 * u ^ 6) / 64 := by
  have hsum : ∑ y : Fin 3 → Fin 4, walkTerm u
        (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν)) =
      (((Finset.univ : Finset (Fin 3 → Fin 4)).val.map
        (fun y => (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν)))).map
          (walkTerm u)).sum := by
    rw [Multiset.map_map]
    rfl
  rw [hsum, cycleFour_walk_multiset_three]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  have hu1 : u ≤ 1 := by linarith
  have p4 := walk_four_two_ext hu hu3
  have p5 := (walk_step hu.le hu1 4 1).trans_lt' p4
  have p6 := (walk_step hu.le hu1 5 0).trans_lt' p5
  rw [walkTerm_of_le hu.le hu1 (by norm_num : 0 ≤ 6),
    walkTerm_of_le hu.le hu1 (by norm_num : 1 ≤ 5),
    walkTerm_of_le hu.le hu1 (by norm_num : 2 ≤ 4), walkTerm_of_le hu.le hu1 (by norm_num : 3 ≤ 3),
    walkTerm_of_one_lt p4, walkTerm_of_one_lt p5, walkTerm_of_one_lt p6]
  push_cast
  ring

theorem exp_neg_two_mul_le_of_half_log {t r : ℝ} (hr : 0 < r) (ht : Real.log (1 / r) / 2 ≤ t) :
    Real.exp (-2 * t) ≤ r := by
  have h := exp_neg_two_mul_le_inv (by positivity : (0 : ℝ) < 1 / r) ht
  rwa [one_div_one_div] at h

theorem cycleFour_closed_ext {t : ℝ} (ht : Real.log (1 / (79 / 200)) / 2 ≤ t) :
    worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t =
        cycleFourInterchangeValue (Real.exp (-2 * t)) ∧
      worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t =
        cycleFourWalkValue (Real.exp (-2 * t)) ∧
      worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t =
        cycleFourThreeWalkValue (Real.exp (-2 * t)) := by
  have hu := exp_neg_two_mul_le_of_half_log (by norm_num) ht
  refine ⟨?_, ?_, ?_⟩
  · rw [cycleFour_interchange_distance, cycleFour_interchange_formula_ext (Real.exp_pos _) hu]
    rfl
  · rw [cycleFour_walk_distance]
    exact cycleFour_walk_formula_four_ext (Real.exp_pos _) hu
  · rw [cycleFour_walk_distance]
    exact cycleFour_walk_formula_three_ext (Real.exp_pos _) hu

theorem cycleFourWalkValue_lt_ext {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 21 / 200) :
    cycleFourWalkValue u < cycleFourInterchangeValue u := by
  unfold cycleFourWalkValue cycleFourInterchangeValue
  have key : 768 * (7 / 6 * u - u ^ 2 / 4 - u ^ 3 / 6 - u ^ 4 / 24 -
      (280 * u + 140 * u ^ 2 - 280 * u ^ 3 - 210 * u ^ 4 + 168 * u ^ 5 + 140 * u ^ 6
        - 40 * u ^ 7 - 35 * u ^ 8) / 256) =
      u * (56 - 612 * u + 712 * u ^ 2 + 598 * u ^ 3 - 504 * u ^ 4 - 420 * u ^ 5 +
        120 * u ^ 6 + 105 * u ^ 7) := by ring
  have h2 : u ^ 2 ≤ (21 / 200) ^ 2 := pow_le_pow_left₀ hu.le hu1 2
  have h5 : u ^ 5 ≤ (21 / 200) ^ 5 := pow_le_pow_left₀ hu.le hu1 5
  have h6 : u ^ 6 ≤ (21 / 200) ^ 6 := pow_le_pow_left₀ hu.le hu1 6
  have hc : 0 ≤ 6800382361786659 / 12800000000000 - 49200839914921 / 64000000000 * u -
      172992376901 / 320000000 * u ^ 2 + 874648719 / 1600000 * u ^ 3 + 3249939 / 8000 * u ^ 4 -
      5241 / 40 * u ^ 5 - 105 * u ^ 6 := by
    nlinarith [pow_pos hu 3, pow_pos hu 4]
  have hb : 0 < 56 - 612 * u + 712 * u ^ 2 + 598 * u ^ 3 - 504 * u ^ 4 - 420 * u ^ 5 +
      120 * u ^ 6 + 105 * u ^ 7 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 21 / 200 - u) hc]
  nlinarith [mul_pos hu hb]

theorem cycleFourThreeWalkValue_lt_ext {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 79 / 200) :
    cycleFourThreeWalkValue u < cycleFourInterchangeValue u := by
  unfold cycleFourThreeWalkValue cycleFourInterchangeValue
  have key : 7 / 6 * u - u ^ 2 / 4 - u ^ 3 / 6 - u ^ 4 / 24 -
      (60 * u + 30 * u ^ 2 - 40 * u ^ 3 - 30 * u ^ 4 + 12 * u ^ 5 + 10 * u ^ 6) / 64 =
      u * (11 / 48 - 23 / 32 * u + 11 / 24 * u ^ 2 + 41 / 96 * u ^ 3 - 3 / 16 * u ^ 4 -
        5 / 32 * u ^ 5) := by ring
  have h2 : u ^ 2 ≤ (79 / 200) ^ 2 := pow_le_pow_left₀ hu.le hu3 2
  have hc : 0 ≤ 4981063441 / 10240000000 - 30113121 / 51200000 * u - 252397 / 768000 * u ^ 2 +
      319 / 1280 * u ^ 3 + 5 / 32 * u ^ 4 := by
    nlinarith [pow_pos hu 3, pow_pos hu 4]
  have hb : 0 < 11 / 48 - 23 / 32 * u + 11 / 24 * u ^ 2 + 41 / 96 * u ^ 3 - 3 / 16 * u ^ 4 -
      5 / 32 * u ^ 5 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 79 / 200 - u) hc]
  nlinarith [mul_pos hu hb]

theorem half_log_le_half_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log a / 2 ≤ Real.log b / 2 := by
  have := Real.log_le_log ha hab
  linarith

theorem cycleFour_walk_lt_ext {t : ℝ} (ht : Real.log (1 / (21 / 200)) / 2 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t <
      worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t := by
  have ht' : Real.log (1 / (79 / 200)) / 2 ≤ t :=
    (half_log_le_half_log (by norm_num) (by norm_num)).trans ht
  obtain ⟨h1, h2, -⟩ := cycleFour_closed_ext ht'
  rw [h1, h2]
  exact cycleFourWalkValue_lt_ext (Real.exp_pos _) (exp_neg_two_mul_le_of_half_log (by norm_num) ht)

theorem cycleFour_three_walk_lt_ext {t : ℝ} (ht : Real.log (1 / (79 / 200)) / 2 ≤ t) :
    worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t <
      worstCaseDistance (generator (interchangeRates 3 cycleFourRates)) t := by
  obtain ⟨h1, -, h3⟩ := cycleFour_closed_ext ht
  rw [h3, cycleFour_three_interchange, h1]
  exact cycleFourThreeWalkValue_lt_ext (Real.exp_pos _)
    (exp_neg_two_mul_le_of_half_log (by norm_num) ht)

theorem cycleFour_mixingTime_lt_ext {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 239 / 2000) :
    mixingTime (generator (independentWalksRates 4 cycleFourRates)) ε <
      mixingTime (generator (interchangeRates 4 cycleFourRates)) ε := by
  refine mixingTime_lt_mixingTime (isReversibleRates_interchange_unitRates 4 _)
    (half_log_nonneg (by norm_num)) hε (fun t ht => cycleFour_walk_lt_ext ht) ?_
    (cycleFour_interchange_small hε)
  have ht' : Real.log (1 / (79 / 200)) / 2 ≤ Real.log (1 / (21 / 200)) / 2 :=
    half_log_le_half_log (by norm_num) (by norm_num)
  rw [(cycleFour_closed_ext ht').1, exp_neg_two_mul_half_log_eq (by norm_num)]
  have hv : cycleFourInterchangeValue (1 / (1 / (21 / 200))) = 1530185573 / 12800000000 := by
    unfold cycleFourInterchangeValue
    norm_num
  rw [hv]
  linarith

theorem cycleFour_three_mixingTime_lt_ext {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 41 / 100) :
    mixingTime (generator (independentWalksRates 3 cycleFourRates)) ε <
      mixingTime (generator (interchangeRates 3 cycleFourRates)) ε := by
  obtain ⟨t, ht, hd⟩ := cycleFour_interchange_small hε
  refine mixingTime_lt_mixingTime (isReversibleRates_interchange_unitRates 3 _)
    (half_log_nonneg (by norm_num)) hε (fun t ht => cycleFour_three_walk_lt_ext ht) ?_
    ⟨t, ht, by rw [cycleFour_three_interchange]; exact hd⟩
  rw [cycleFour_three_interchange, (cycleFour_closed_ext le_rfl).1,
    exp_neg_two_mul_half_log_eq (by norm_num)]
  have hv : cycleFourInterchangeValue (1 / (1 / (79 / 200))) = 15764778719 / 38400000000 := by
    unfold cycleFourInterchangeValue
    norm_num
  rw [hv]
  linarith

theorem cor_cycle_ranges :
    (∀ ε : ℝ, 0 < ε → ε ≤ 27359 / 240000 →
      mixingTime (generator (independentWalksRates 4 cycleFourRates)) ε <
        mixingTime (generator (interchangeRates 4 cycleFourRates)) ε) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 689 / 1944 →
      mixingTime (generator (independentWalksRates 3 cycleFourRates)) ε <
        mixingTime (generator (interchangeRates 3 cycleFourRates)) ε) ∧
    (∀ t : ℝ, Real.exp (-2 * t) ≤ 79 / 200 →
      worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t =
          cycleFourInterchangeValue (Real.exp (-2 * t)) ∧
        worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t =
          cycleFourWalkValue (Real.exp (-2 * t)) ∧
        worstCaseDistance (generator (independentWalksRates 3 cycleFourRates)) t =
          cycleFourThreeWalkValue (Real.exp (-2 * t))) ∧
    (∀ t : ℝ, Real.exp (-2 * t) ≤ 21 / 200 →
      worstCaseDistance (generator (independentWalksRates 4 cycleFourRates)) t <
        worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 239 / 2000 →
      mixingTime (generator (independentWalksRates 4 cycleFourRates)) ε <
        mixingTime (generator (interchangeRates 4 cycleFourRates)) ε) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 41 / 100 →
      mixingTime (generator (independentWalksRates 3 cycleFourRates)) ε <
        mixingTime (generator (interchangeRates 3 cycleFourRates)) ε := by
  have hlog : ∀ {t r : ℝ}, 0 < r → Real.exp (-2 * t) ≤ r → Real.log (1 / r) / 2 ≤ t := by
    intro t r hr h
    have h1 := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  refine ⟨fun ε hε h => cycleFour_mixingTime_lt_ext hε (by linarith),
    fun ε hε h => cycleFour_three_mixingTime_lt_ext hε (by linarith),
    fun t h => cycleFour_closed_ext (hlog (by norm_num) h),
    fun t h => cycleFour_walk_lt_ext (hlog (by norm_num) h),
    fun ε hε h => cycleFour_mixingTime_lt_ext hε h,
    fun ε hε h => cycleFour_three_mixingTime_lt_ext hε h⟩

end

end P0049
