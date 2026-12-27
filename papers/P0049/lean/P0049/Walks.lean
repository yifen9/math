module

public import P0049.Labels

@[expose] public section

namespace P0049

open B0155 Matrix Finset

noncomputable section

theorem totalVariation_vecMul_le_mul {S : Type} [Fintype S] [DecidableEq S] (μ ν : S → ℝ)
    (hsum : ∑ z, μ z = ∑ z, ν z) (K : Matrix S S ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ z z', totalVariation (K z) (K z') ≤ c) :
    totalVariation (μ ᵥ* K) (ν ᵥ* K) ≤ totalVariation μ ν * c := by
  set D : S → ℝ := fun z => μ z - ν z
  set m := totalVariation μ ν
  have hsD : ∑ z, D z = 0 := by
    simp only [D, Finset.sum_sub_distrib, hsum, sub_self]
  set Dp : S → ℝ := fun z => max (D z) 0
  set Dm : S → ℝ := fun z => max (-D z) 0
  have hD : ∀ z, D z = Dp z - Dm z := fun z => by
    simp only [Dp, Dm]
    rcases le_total (D z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have habs : ∀ z, |D z| = Dp z + Dm z := fun z => by
    simp only [Dp, Dm]
    rcases le_total (D z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
      ring
  have hpm : ∑ z, Dp z = ∑ z, Dm z := by
    have := hsD
    simp only [hD, Finset.sum_sub_distrib] at this
    linarith
  have h2m : ∑ z, |D z| = 2 * m := by
    simp only [m, totalVariation, D]
    ring
  have hm : ∑ z, Dp z = m := by
    have h2 := h2m
    simp only [habs, Finset.sum_add_distrib] at h2
    linarith
  have hDp0 : ∀ z, 0 ≤ Dp z := fun z => le_max_right _ _
  have hDm0 : ∀ z, 0 ≤ Dm z := fun z => le_max_right _ _
  rcases (totalVariation_nonneg μ ν).eq_or_lt with h0 | hpos
  · have hz : ∀ z, D z = 0 := by
      intro z
      have : |D z| ≤ 0 := by
        have hle : |D z| ≤ ∑ z, |D z| :=
          Finset.single_le_sum (f := fun z => |D z|) (fun z _ => abs_nonneg _) (mem_univ z)
        have : m = 0 := h0.symm
        linarith
      exact abs_nonpos_iff.1 this
    have he : μ = ν := funext fun z => by have := hz z; simp only [D] at this; linarith
    rw [he]
    unfold totalVariation
    simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_div]
    exact mul_nonneg h0.le hc
  have hy : ∀ y, (μ ᵥ* K) y - (ν ᵥ* K) y =
      (∑ z, ∑ z', Dp z * Dm z' * (K z y - K z' y)) / m := by
    intro y
    have e1 : (μ ᵥ* K) y - (ν ᵥ* K) y = ∑ z, Dp z * K z y - ∑ z, Dm z * K z y := by
      simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := hD z
      simp only [D] at this
      rw [show μ z * K z y - ν z * K z y = (μ z - ν z) * K z y by ring, this]
      ring
    have hA : ∑ z, ∑ z', Dp z * Dm z' * K z y = (∑ z', Dm z') * ∑ z, Dp z * K z y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z' _ => by ring
    have hB : ∑ z, ∑ z', Dp z * Dm z' * K z' y = (∑ z, Dp z) * ∑ z', Dm z' * K z' y := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    have e2 : ∑ z, ∑ z', Dp z * Dm z' * (K z y - K z' y) =
        ∑ z, ∑ z', Dp z * Dm z' * K z y - ∑ z, ∑ z', Dp z * Dm z' * K z' y := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hm0 : m ≠ 0 := hpos.ne'
    rw [e1, e2, hA, hB, ← hpm, hm]
    field_simp
  have hpos' : 0 < m := hpos
  unfold totalVariation
  simp only [hy, abs_div, abs_of_pos hpos']
  have hb : ∀ y, |∑ z, ∑ z', Dp z * Dm z' * (K z y - K z' y)| ≤
      ∑ z, ∑ z', Dp z * Dm z' * |K z y - K z' y| := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z' _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hDp0 z) (hDm0 z'))]
  have hsumy : ∑ y, (∑ z, ∑ z', Dp z * Dm z' * |K z y - K z' y|) =
      ∑ z, ∑ z', Dp z * Dm z' * (2 * totalVariation (K z) (K z')) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← Finset.mul_sum]
    unfold totalVariation
    ring
  have hK' : ∑ z, ∑ z', Dp z * Dm z' * (2 * totalVariation (K z) (K z')) ≤ 2 * c * (m * m) := by
    calc ∑ z, ∑ z', Dp z * Dm z' * (2 * totalVariation (K z) (K z'))
        ≤ ∑ z, ∑ z', Dp z * Dm z' * (2 * c) := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_
          exact mul_le_mul_of_nonneg_left (by linarith [hK z z'])
            (mul_nonneg (hDp0 z) (hDm0 z'))
      _ = 2 * c * ((∑ z, Dp z) * ∑ z', Dm z') := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ => by ring
      _ = 2 * c * (m * m) := by rw [← hpm, hm]
  have hm0 : m ≠ 0 := hpos.ne'
  calc (∑ y, |∑ z, ∑ z', Dp z * Dm z' * (K z y - K z' y)| / m) / 2
      ≤ (∑ y, (∑ z, ∑ z', Dp z * Dm z' * |K z y - K z' y|) / m) / 2 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
        exact div_le_div_of_nonneg_right (hb y) hpos.le
    _ = (∑ z, ∑ z', Dp z * Dm z' * (2 * totalVariation (K z) (K z'))) / m / 2 := by
        rw [← Finset.sum_div, hsumy]
    _ ≤ (2 * c * (m * m)) / m / 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hK' hpos.le) (by norm_num)
    _ = m * c := by
        field_simp

theorem worstCaseDistance_add_le {S : Type} [Fintype S] [DecidableEq S] {q : S → S → ℝ}
    (hq : IsReversibleRates q) (s t : ℝ) :
    worstCaseDistance (generator q) (s + t) ≤
      worstCaseDistance (generator q) s * pairDistance (generator q) t := by
  refine worstCaseDistance_le
    (mul_nonneg (worstCaseDistance_nonneg _ _) (pairDistance_nonneg _ _)) fun x => ?_
  have hN : (0 : ℝ) < Fintype.card S := by
    have : Nonempty S := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  rw [transitionMatrix_add_apply]
  have hπ : (fun _ : S => 1 / (Fintype.card S : ℝ)) =
      (fun _ : S => 1 / (Fintype.card S : ℝ)) ᵥ* transitionMatrix (generator q) t :=
    (const_vecMul_transitionMatrix hq.1 t _).symm
  have hs1 : ∑ z, transitionMatrix (generator q) s x z =
      ∑ _z : S, 1 / (Fintype.card S : ℝ) := by
    rw [sum_transitionMatrix_row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_one_div_cancel hN.ne').symm
  calc totalVariation (transitionMatrix (generator q) s x ᵥ* transitionMatrix (generator q) t)
        (fun _ => 1 / (Fintype.card S : ℝ))
      = totalVariation (transitionMatrix (generator q) s x ᵥ* transitionMatrix (generator q) t)
          ((fun _ : S => 1 / (Fintype.card S : ℝ)) ᵥ* transitionMatrix (generator q) t) := by
        rw [← hπ]
    _ ≤ totalVariation (transitionMatrix (generator q) s x)
          (fun _ => 1 / (Fintype.card S : ℝ)) * pairDistance (generator q) t :=
        totalVariation_vecMul_le_mul _ _ hs1 _ (pairDistance_nonneg _ _)
          (le_pairDistance _ t)
    _ ≤ worstCaseDistance (generator q) s * pairDistance (generator q) t :=
        mul_le_mul_of_nonneg_right (totalVariation_le_worstCaseDistance _ s x)
          (pairDistance_nonneg _ _)

theorem worstCaseDistance_two_mul_le {S : Type} [Fintype S] [DecidableEq S] {q : S → S → ℝ}
    (hq : IsReversibleRates q) (T : ℝ) :
    worstCaseDistance (generator q) (2 * T) ≤ 2 * worstCaseDistance (generator q) T ^ 2 := by
  rw [two_mul]
  have h := worstCaseDistance_add_le hq T T
  have h2 := pairDistance_le_two_mul hq T
  have h0 := worstCaseDistance_nonneg (generator q) T
  nlinarith

theorem cor_walk_submultiplicative :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (q : S → S → ℝ), IsReversibleRates q →
      (∀ s t : ℝ, worstCaseDistance (generator q) (s + t) ≤
        worstCaseDistance (generator q) s * pairDistance (generator q) t) ∧
      ∀ T : ℝ, worstCaseDistance (generator q) (2 * T) ≤
        2 * worstCaseDistance (generator q) T ^ 2 :=
  fun _ _ _ _ hq => ⟨worstCaseDistance_add_le hq, worstCaseDistance_two_mul_le hq⟩

theorem mixingTime_walk_half_le_two {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w)
    (hc : IsConnectedEdgeRates w) {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    mixingTime (generator w) (δ / 2) ≤ 2 * mixingTime (generator w) δ := by
  set T := mixingTime (generator w) δ
  have hT0 : 0 ≤ T := mixingTime_nonneg _ _
  have hT := worstCaseDistance_walk_mixingTime_le hw hc hδ
  have h2 := worstCaseDistance_two_mul_le (isReversibleRates_of_isEdgeRates hw) T
  have h0 := worstCaseDistance_nonneg (generator w) T
  have hsq : worstCaseDistance (generator w) T ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h0 hT 2
  refine mixingTime_le (by linarith) (h2.trans ?_)
  nlinarith

theorem one_walker_versus_many_five :
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        mixingTime (generator (independentWalksRates 1 w)) (ε / k) ≤
          5 * mixingTime (generator (independentWalksRates k w)) ε := by
  intro n w hn hw hc k hk ε hε hε4
  set T := mixingTime (generator (independentWalksRates k w)) ε
  have hT0 : 0 ≤ T := mixingTime_nonneg _ _
  have hrevk := isReversibleRates_independentWalksRates (k := k) hw.1 hw.2.2
  have hTk : worstCaseDistance (generator (independentWalksRates k w)) T ≤ ε :=
    worstCaseDistance_mixingTime_le hrevk hε.le (exists_independentWalks_le hw hc k hε)
  have hb := single_walk_bounds hw hn hk hε hε4 hT0 hTk
  have hrev := isReversibleRates_of_isEdgeRates hw
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set m₁ := worstCaseDistance (generator w) T
  have hm0 : 0 ≤ m₁ := worstCaseDistance_nonneg _ _
  have hn0 : (n : ℝ) = (Fintype.card (Fin n) : ℝ) := by simp
  have hm1 : m₁ ≤ ε := worstCaseDistance_le hε.le fun a => by
    rw [← hn0]
    exact (hb a).1
  have hm2 : m₁ ^ 2 ≤ 8 * ε / (3 * k) := by
    have hs : m₁ ≤ Real.sqrt (8 * ε / (3 * k)) := worstCaseDistance_le (Real.sqrt_nonneg _)
      fun a => by
        rw [← hn0]
        exact Real.le_sqrt_of_sq_le (hb a).2
    calc m₁ ^ 2 ≤ Real.sqrt (8 * ε / (3 * k)) ^ 2 := pow_le_pow_left₀ hm0 hs 2
      _ = 8 * ε / (3 * k) := Real.sq_sqrt (by positivity)
  set D := pairDistance (generator w)
  have hD1 : D T ≤ 2 * m₁ := pairDistance_le_two_mul hrev T
  have hD1' : 0 ≤ D T := pairDistance_nonneg _ _
  have hD2 : D (2 * T) ≤ D T * D T := by
    rw [two_mul]
    exact pairDistance_add hrev hT0 hT0
  have hD2' : 0 ≤ D (2 * T) := pairDistance_nonneg _ _
  have hD4 : D (4 * T) ≤ D (2 * T) * D (2 * T) := by
    rw [show 4 * T = 2 * T + 2 * T by ring]
    exact pairDistance_add hrev (by linarith) (by linarith)
  have hD4' : 0 ≤ D (4 * T) := pairDistance_nonneg _ _
  have h5 : worstCaseDistance (generator w) (5 * T) ≤ m₁ * D (4 * T) := by
    rw [show 5 * T = T + 4 * T by ring]
    exact worstCaseDistance_add_le hrev T (4 * T)
  have hsq : D (2 * T) ≤ 4 * m₁ ^ 2 := by nlinarith
  have hD4b : D (4 * T) ≤ (4 * m₁ ^ 2) ^ 2 := by nlinarith
  have hbound : m₁ * D (4 * T) ≤ 16 * m₁ ^ 2 * m₁ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hD4b hm0
    nlinarith
  have hm3 : m₁ ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ hm0 hm1 3
  have he3 : ε ^ 3 ≤ 1 / 64 := by
    have : ε ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hε.le hε4 3
    linarith [show ((1 : ℝ) / 4) ^ 3 = 1 / 64 by norm_num]
  have hfin : 16 * m₁ ^ 2 * m₁ ^ 3 ≤ ε / k := by
    have hA : 16 * m₁ ^ 2 * m₁ ^ 3 ≤ 16 * (8 * ε / (3 * k)) * (1 / 64) := by
      have h1 : m₁ ^ 3 ≤ 1 / 64 := hm3.trans he3
      have h2 : 0 ≤ m₁ ^ 3 := by positivity
      have h3 : 0 ≤ m₁ ^ 2 := by positivity
      calc 16 * m₁ ^ 2 * m₁ ^ 3 ≤ 16 * (8 * ε / (3 * k)) * m₁ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) h2
        _ ≤ 16 * (8 * ε / (3 * k)) * (1 / 64) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hB : 16 * (8 * ε / (3 * k)) * (1 / 64) ≤ ε / k := by
      rw [show 16 * (8 * ε / (3 * k)) * (1 / 64) = 2 / 3 * (ε / k) by ring]
      have : 0 ≤ ε / k := by positivity
      linarith
    linarith
  rw [mixingTime_one_walker]
  exact mixingTime_le (by linarith) (h5.trans (hbound.trans hfin))

theorem cor_local_conditional_two : ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n →
    IsEdgeRates w → IsConnectedEdgeRates w → ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ B : ℝ, 0 ≤ B →
        (k = n ∨ mixingTime (generator (exclusionRates k w)) (ε / 2) ≤
          B * mixingTime (generator (independentWalksRates 1 w)) (ε / (2 * k))) →
        mixingTime (generator (interchangeRates k w)) ε ≤
            (106580 + 2 * B) * mixingTime (generator (independentWalksRates 1 w)) (ε / k) ∧
          (106580 + 2 * B) * mixingTime (generator (independentWalksRates 1 w)) (ε / k) ≤
            5 * (106580 + 2 * B) * mixingTime (generator (independentWalksRates k w)) ε := by
  intro n w hn hw hc k hk hkn ε hε hε4 B hB hloc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < ε / k := by positivity
  have hδ4 : ε / k ≤ 1 / 4 := (div_le_self hε.le hkR).trans hε4
  have ht0 : 0 ≤ mixingTime (generator w) (ε / k) := mixingTime_nonneg _ _
  have h0 := thm_exclusion n w hn hw hc k hk hkn ε hε hε4
  have hl := log_term_le hn hw hc hk hε hε4
  have hEX : mixingTime (generator (exclusionRates k w)) (ε / 2) ≤
      2 * B * mixingTime (generator w) (ε / k) := by
    rcases hloc with hkn' | h
    · subst hkn'
      rw [mixingTime_exclusion_full w (by positivity)]
      exact mul_nonneg (mul_nonneg (by norm_num) hB) ht0
    · rw [mixingTime_one_walker, show ε / (2 * k) = ε / k / 2 by ring] at h
      have hb := mixingTime_walk_half_le_two hw hc hδ hδ4
      have := mul_le_mul_of_nonneg_left hb hB
      linarith
  have hE := one_walker_versus_many_five n w hn hw hc k hk ε hε hε4
  refine ⟨?_, ?_⟩
  · rw [mixingTime_one_walker]
    linarith
  · have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 106580 + 2 * B)
    linarith

theorem cor_walks_of_exclusion_two :
    (∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ k : ℕ, 1 ≤ k → k < n → ∀ η : ℝ, 0 < η → η < 1 →
        mixingTime (generator (exclusionRates k w)) η ≤
          34 * mixingTime (generator (independentWalksRates 1 w)) (η / (min k (n - k) : ℕ))) →
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        mixingTime (generator (interchangeRates k w)) ε ≤
          106648 * mixingTime (generator (independentWalksRates 1 w)) (ε / k) ∧
        mixingTime (generator (interchangeRates k w)) ε ≤
          533240 * mixingTime (generator (independentWalksRates k w)) ε := by
  intro hE n w hn hw hc k hk hkn ε hε hε4
  have hloc : k = n ∨ mixingTime (generator (exclusionRates k w)) (ε / 2) ≤
      34 * mixingTime (generator (independentWalksRates 1 w)) (ε / (2 * k)) := by
    rcases eq_or_lt_of_le hkn with h | h
    · exact Or.inl h
    refine Or.inr ((hE n w hn hw hc k hk h (ε / 2) (by positivity) (by linarith)).trans ?_)
    have hm1 : 1 ≤ min k (n - k) := le_min hk (by omega)
    have hmk : min k (n - k) ≤ k := min_le_left _ _
    have hm1R : (1 : ℝ) ≤ (min k (n - k) : ℕ) := by exact_mod_cast hm1
    have hmkR : ((min k (n - k) : ℕ) : ℝ) ≤ k := by exact_mod_cast hmk
    have hkR : (0 : ℝ) < k := by linarith
    have hle : ε / (2 * k) ≤ ε / 2 / (min k (n - k) : ℕ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hε.le (by linarith) (by linarith)
    rw [mixingTime_one_walker, mixingTime_one_walker]
    exact mul_le_mul_of_nonneg_left
      (mixingTime_walk_antitone hw hc (div_pos hε (by linarith)) hle) (by norm_num)
  obtain ⟨h1, h2⟩ := cor_local_conditional_two n w hn hw hc k hk hkn ε hε hε4 34 (by norm_num)
    hloc
  exact ⟨by linarith, by linarith⟩

end

end P0049
