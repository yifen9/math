module

public import P0049.Theorems

@[expose] public section

namespace P0049

open B0155 Matrix Finset

noncomputable section

theorem cor_two_sided : ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w →
    IsConnectedEdgeRates w → ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      mixingTime (generator (exclusionRates k w)) ε ≤
        mixingTime (generator (interchangeRates k w)) ε ∧
      mixingTime (generator (interchangeRates k w)) ε ≤
        mixingTime (generator (exclusionRates k w)) (ε / 2) +
          53290 / spectralGap w * Real.log (k / ε) := by
  intro n w hn hw hc k hk hkn ε hε hε4
  refine ⟨?_, thm_exclusion n w hn hw hc k hk hkn ε hε hε4⟩
  obtain ⟨t, ht, hd⟩ := exists_exclusion_le randomTranspositionTraceBound hn hw hc hkn
    (δ := ε / 2) (by positivity)
  have hγ := spectralGap_pos hw hn hc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log (k / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hI := worstCaseDistance_interchange_le_of_exclusion randomTranspositionTraceBound hn hw hc
    hk hkn hε hε4 ht hd
  exact mixingTime_le_mixingTime_of_le
    (fun s _ hs => (worstCaseDistance_exclusion_le w s).trans hs)
    ⟨_, add_nonneg ht (mul_nonneg (div_nonneg (by norm_num) hγ.le) hlog), hI⟩

theorem cor_full_occupancy : ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n →
    IsEdgeRates w → IsConnectedEdgeRates w →
      mixingTime (generator (interchangeRates n w)) (1 / 4) ≤
        159870 / spectralGap w * Real.log n :=
  mixingTime_interchange_le_log randomTranspositionTraceBound

theorem cor_walks_of_exclusion :
    (∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ k : ℕ, 1 ≤ k → k < n → ∀ η : ℝ, 0 < η → η < 1 →
        mixingTime (generator (exclusionRates k w)) η ≤
          34 * mixingTime (generator (independentWalksRates 1 w)) (η / (min k (n - k) : ℕ))) →
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        mixingTime (generator (interchangeRates k w)) ε ≤
          106682 * mixingTime (generator (independentWalksRates 1 w)) (ε / k) ∧
        mixingTime (generator (interchangeRates k w)) ε ≤
          640092 * mixingTime (generator (independentWalksRates k w)) ε :=
  labelled_versus_walks_of_exclusion_bound randomTranspositionTraceBound

theorem cor_local_conditional : ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n →
    IsEdgeRates w → IsConnectedEdgeRates w → ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ B : ℝ, 0 ≤ B →
        (k = n ∨ mixingTime (generator (exclusionRates k w)) (ε / 2) ≤
          B * mixingTime (generator (independentWalksRates 1 w)) (ε / (2 * k))) →
        mixingTime (generator (interchangeRates k w)) ε ≤
            (106580 + 3 * B) * mixingTime (generator (independentWalksRates 1 w)) (ε / k) ∧
          (106580 + 3 * B) * mixingTime (generator (independentWalksRates 1 w)) (ε / k) ≤
            6 * (106580 + 3 * B) * mixingTime (generator (independentWalksRates k w)) ε := by
  intro n w hn hw hc k hk hkn ε hε hε4 B hB hloc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < ε / k := by positivity
  have hδ4 : ε / k ≤ 1 / 4 := (div_le_self hε.le hkR).trans hε4
  have ht0 : 0 ≤ mixingTime (generator w) (ε / k) := mixingTime_nonneg _ _
  have h0 := thm_exclusion n w hn hw hc k hk hkn ε hε hε4
  have hl := log_term_le hn hw hc hk hε hε4
  have hEX : mixingTime (generator (exclusionRates k w)) (ε / 2) ≤
      3 * B * mixingTime (generator w) (ε / k) := by
    rcases hloc with hkn' | h
    · subst hkn'
      rw [mixingTime_exclusion_full w (by positivity)]
      exact mul_nonneg (mul_nonneg (by norm_num) hB) ht0
    · rw [mixingTime_one_walker, show ε / (2 * k) = ε / k / 2 by ring] at h
      have hb := mixingTime_walk_half_le hw hc hδ hδ4
      have := mul_le_mul_of_nonneg_left hb hB
      linarith
  have hE := one_walker_versus_many n w hn hw hc k hk ε hε hε4
  refine ⟨?_, ?_⟩
  · rw [mixingTime_one_walker]
    linarith
  · have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 106580 + 3 * B)
    linarith

theorem cor_time_split : ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w →
    IsConnectedEdgeRates w → ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      worstCaseDistance (generator (interchangeRates k w)) (s + t) ≤
        worstCaseDistance (generator (exclusionRates k w)) s +
          Real.sqrt (Real.exp (k ^ 2 * Real.exp (-(spectralGap w * t / 146 ^ 2))) - 1) / 2 := by
  intro n w hn hw hc k hk hkn s t hs ht
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  set L := generator (interchangeRates k w)
  have hrevL : IsReversibleRates (interchangeRates k w) :=
    isReversibleRates_interchangeRates hw.2.2
  set N : ℝ := (Fintype.card (Fin k ↪ Fin n) : ℝ)
  set M : ℝ := (Fintype.card {A : Finset (Fin n) // A.card = k} : ℝ)
  have hNM : N = k.factorial * M := by
    simp only [N, M]
    exact_mod_cast card_embedding_eq_mul n k
  have hM : 0 < M := by
    simp only [M]
    exact_mod_cast Fintype.card_pos_iff.2 ⟨occupiedSet (Fin.castLEEmb hkn)⟩
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hN : 0 < N := by rw [hNM]; exact mul_pos hfac hM
  have hN0 : N ≠ 0 := hN.ne'
  refine worstCaseDistance_le (add_nonneg (worstCaseDistance_nonneg _ _) (by positivity))
    fun x₀ => ?_
  set μ := transitionMatrix L s x₀
  set ν := transitionMatrix (generator (exclusionRates k w)) s (occupiedSet x₀)
  have hμ0 : ∀ z, 0 ≤ μ z := fun z =>
    transitionMatrix_nonneg (fun a b _ => hrevL.2 a b) hs x₀ z
  have hν : ∀ A, ∑ z ∈ univ.filter (fun z => occupiedSet z = A), μ z = ν A := fun A =>
    sum_filter_transitionMatrix (generator_interchange_comp_occupiedSet w) s x₀ A
  set U : ℝ := 1 / M
  set μ' : (Fin k ↪ Fin n) → ℝ := fun z =>
    if ν (occupiedSet z) = 0 then U / k.factorial else U * μ z / ν (occupiedSet z)
  set f : (Fin k ↪ Fin n) → ℝ := fun z => N * μ' z
  have hν0 : ∀ A, 0 ≤ ν A := fun A => by
    rw [← hν A]
    exact Finset.sum_nonneg fun z _ => hμ0 z
  have hμ'0 : ∀ z, 0 ≤ μ' z := fun z => by
    simp only [μ']
    split_ifs
    · positivity
    · exact div_nonneg (mul_nonneg (by positivity) (hμ0 z)) (hν0 _)
  have hfib : ∀ A, ∑ z ∈ univ.filter (fun z => occupiedSet z = A), μ' z = U := by
    intro A
    have hc' := card_occupiedSet_fibre (n := n) A
    rw [Finset.sum_congr rfl fun z hz => by
      rw [show μ' z = if ν A = 0 then U / k.factorial else U * μ z / ν A by
        simp only [μ', (Finset.mem_filter.1 hz).2]]]
    by_cases hA : ν A = 0
    · simp only [hA, ite_true, Finset.sum_const, hc', nsmul_eq_mul]
      field_simp
    · simp only [hA, ite_false]
      rw [← Finset.sum_div, ← Finset.mul_sum, hν A]
      field_simp
  have hsumμ' : ∑ z, μ' z = 1 := by
    rw [← Finset.sum_fiberwise univ occupiedSet μ']
    simp only [hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_one_div _ _).trans (div_self hM.ne')
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg hN.le (hμ'0 z)
  have hfsum : ∑ z, f z = Fintype.card (Fin k ↪ Fin n) := by
    simp only [f]
    rw [← Finset.mul_sum, hsumμ', mul_one]
  have horbit : ∀ x, ∑ π : Equiv.Perm (Fin k), f (π.toEmbedding.trans x) = k.factorial := by
    intro x
    rw [sum_rightOrbit]
    simp only [f]
    rw [← Finset.mul_sum, hfib, hNM]
    simp only [U]
    field_simp
  have hTV1 : totalVariation μ μ' ≤ worstCaseDistance (generator (exclusionRates k w)) s := by
    have e : ∑ z, |μ z - μ' z| = ∑ A, |ν A - U| := by
      rw [← Finset.sum_fiberwise univ occupiedSet fun z => |μ z - μ' z|]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hc' := card_occupiedSet_fibre (n := n) A
      rw [Finset.sum_congr rfl fun z hz => by
        rw [show μ' z = if ν A = 0 then U / k.factorial else U * μ z / ν A by
          simp only [μ', (Finset.mem_filter.1 hz).2]]]
      by_cases hA : ν A = 0
      · have hz0 : ∀ z ∈ univ.filter (fun z => occupiedSet z = A), μ z = 0 := by
          have := hν A
          rw [hA] at this
          exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hμ0 z).1 this
        rw [Finset.sum_congr rfl fun z hz => by rw [hz0 z hz, ite_eq_left hA]]
        rw [Finset.sum_const, hc', nsmul_eq_mul, hA, zero_sub, abs_neg, zero_sub, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ U / k.factorial),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ U)]
        field_simp
      · have hApos : 0 < ν A := lt_of_le_of_ne (hν0 A) (Ne.symm hA)
        have e2 : ∀ z, |μ z - (if ν A = 0 then U / k.factorial else U * μ z / ν A)| =
            |ν A - U| / ν A * μ z := by
          intro z
          rw [ite_eq_right hA]
          rw [show μ z - U * μ z / ν A = (ν A - U) / ν A * μ z by field_simp]
          rw [abs_mul, abs_div, abs_of_pos hApos, abs_of_nonneg (hμ0 z)]
        rw [Finset.sum_congr rfl fun z _ => e2 z, ← Finset.mul_sum, hν A]
        field_simp
    have h2 := totalVariation_le_worstCaseDistance (generator (exclusionRates k w)) s
      (occupiedSet x₀)
    unfold totalVariation at h2 ⊢
    rw [e]
    exact h2
  have hμ'f : μ' = fun z => f z / Fintype.card (Fin k ↪ Fin n) := by
    funext z
    show μ' z = N * μ' z / N
    exact (mul_div_cancel_left₀ _ hN0).symm
  have hTV2 : totalVariation (μ' ᵥ* transitionMatrix L t)
      (fun _ => 1 / (Fintype.card (Fin k ↪ Fin n) : ℝ)) ≤
        Real.sqrt (Real.exp (k ^ 2 * Real.exp (-(spectralGap w * t / 146 ^ 2))) - 1) / 2 := by
    rw [hμ'f]
    refine (totalVariation_le_sqrt_of_density hrevL t f hfsum).trans ?_
    have hkey := sum_mul_transitionMatrix_interchange_le randomTranspositionTraceBound hn hw hc
      hk hkn ht hf0 horbit
    rw [hfsum] at hkey
    have hu : 2 * t * (spectralGap w / (146 ^ 2 * k)) * k / 2 = spectralGap w * t / 146 ^ 2 := by
      calc 2 * t * (spectralGap w / (146 ^ 2 * k)) * k / 2 =
          spectralGap w * t / 146 ^ 2 * (k / k) := by ring
        _ = spectralGap w * t / 146 ^ 2 := by rw [div_self hk0, mul_one]
    rw [hu] at hkey
    have h3 : (∑ x, f x * (transitionMatrix L (2 * t) *ᵥ f) x) /
        Fintype.card (Fin k ↪ Fin n) ≤
          Real.exp (k ^ 2 * Real.exp (-(spectralGap w * t / 146 ^ 2))) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (Fin k ↪ Fin n))]
      exact hkey
    have h4 := Real.sqrt_le_sqrt (sub_le_sub_right h3 1)
    linarith
  have hTV3 : totalVariation (μ ᵥ* transitionMatrix L t) (μ' ᵥ* transitionMatrix L t) ≤
      worstCaseDistance (generator (exclusionRates k w)) s :=
    (totalVariation_vecMul_le (fun i j => transitionMatrix_nonneg (fun a b _ => hrevL.2 a b) ht i j)
      (sum_transitionMatrix_row _ t) μ μ').trans hTV1
  have hrow : transitionMatrix L (s + t) x₀ = μ ᵥ* transitionMatrix L t :=
    transitionMatrix_add_apply L s t x₀
  rw [hrow]
  calc _ ≤ totalVariation (μ ᵥ* transitionMatrix L t) (μ' ᵥ* transitionMatrix L t) +
        totalVariation (μ' ᵥ* transitionMatrix L t)
          (fun _ => 1 / (Fintype.card (Fin k ↪ Fin n) : ℝ)) := totalVariation_triangle _ _ _
    _ ≤ _ := add_le_add hTV3 hTV2

theorem occupiedSet_bijective_one (n : ℕ) :
    Function.Bijective (occupiedSet (n := n) (k := 1)) := by
  refine ⟨fun x y hxy => ?_, fun A => exists_occupiedSet_eq A⟩
  have hc := card_occupiedSet_fibre (n := n) (k := 1) (occupiedSet x)
  rw [Nat.factorial_one] at hc
  have hx : x ∈ univ.filter (fun z : Fin 1 ↪ Fin n => occupiedSet z = occupiedSet x) := by simp
  have hy : y ∈ univ.filter (fun z : Fin 1 ↪ Fin n => occupiedSet z = occupiedSet x) := by
    simp [hxy]
  exact Finset.card_le_one.1 hc.le x hx y hy

theorem cor_one_label :
    (∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
      worstCaseDistance (generator (interchangeRates 1 w)) t =
        worstCaseDistance (generator (exclusionRates 1 w)) t) ∧
    (∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ),
      mixingTime (generator (interchangeRates 1 w)) ε =
        mixingTime (generator (exclusionRates 1 w)) ε) ∧
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        mixingTime (generator (interchangeRates 1 w)) ε =
          mixingTime (generator (exclusionRates 1 w)) ε ∧
        mixingTime (generator (exclusionRates 1 w)) ε ≤
          mixingTime (generator (exclusionRates 1 w)) (ε / 2) := by
  have hd : ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
      worstCaseDistance (generator (interchangeRates 1 w)) t =
        worstCaseDistance (generator (exclusionRates 1 w)) t := fun n w t =>
    (worstCaseDistance_eq_of_bijective (generator_interchange_comp_occupiedSet w)
      (occupiedSet_bijective_one n) t).symm
  have hm : ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ),
      mixingTime (generator (interchangeRates 1 w)) ε =
        mixingTime (generator (exclusionRates 1 w)) ε := fun n w ε =>
    (mixingTime_eq_of_bijective (generator_interchange_comp_occupiedSet w)
      (occupiedSet_bijective_one n) ε).symm
  refine ⟨hd, hm, fun n w hn hw hc ε hε _ => ⟨hm n w ε, ?_⟩⟩
  have hex := exists_exclusion_le randomTranspositionTraceBound hn hw hc (k := 1) (by omega)
    (δ := ε / 2) (by positivity)
  have h := worstCaseDistance_mixingTime_le (isReversibleRates_exclusionRates hw.2.2)
    (by positivity) hex
  exact mixingTime_le (mixingTime_nonneg _ _) (h.trans (by linarith))

end

end P0049
