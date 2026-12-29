module

public import P0043.Flags

@[expose] public section

namespace P0043

open B0114 Matrix MeasureTheory ProbabilityTheory

theorem example_threshold_words :
    (![0, 0, 1, 2] : Fin 4 → Fin 3) ∈ thresholdWords 3 4 {1, 2} ∧
      (![1, 2, 0, 0] : Fin 4 → Fin 3) ∈ thresholdWords 3 4 {1, 2} ∧
      Finset.univ.filter (fun t : Fin 4 => ((![0, 0, 1, 2] : Fin 4 → Fin 3) t).val < 2 ∧
        ((![1, 2, 0, 0] : Fin 4 → Fin 3) t).val < 1) = {2} := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [thresholdWords, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  · simp only [thresholdWords, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  · decide

theorem example_zero_factor (K : Type) [Field K] (fl fl' : FlagPair K 3 {1, 2})
    (h : fl'.P 1 = fl.Q 2) : ((adaptedMatrix fl)⁻¹ * adaptedMatrix fl') 1 0 = 0 := by
  have hJ : ∀ a ∈ ({1, 2} : Finset ℕ), 1 ≤ a ∧ a < 3 := by decide
  exact inv_mul_adaptedMatrix_eq_zero fl fl' hJ (by decide) (by decide) h 0 1 (by decide)
    (by decide)

theorem centeredSumProbability_empty (n : ℕ) : centeredSumProbability n ∅ = 1 := by
  rw [centeredSumProbability_eq_measureReal]
  calc _ = (stdGaussianPi n).real Set.univ :=
        congrArg (Measure.real _) (Set.ext fun ω => by simp)
    _ = 1 := probReal_univ

theorem centralRange_empty_three {δ : ℝ} (h1 : 1 / 3 < δ) :
    ((Finset.Icc 1 (3 - 1)).filter fun a : ℕ =>
      δ * ((3 : ℕ) : ℝ) ≤ a ∧ (a : ℝ) ≤ (1 - δ) * ((3 : ℕ) : ℝ)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro a ha
  rw [Finset.mem_Icc] at ha
  have hcases : a = 1 ∨ a = 2 := by omega
  rintro ⟨h3, h4⟩
  rcases hcases with rfl | rfl
  · push_cast at h3
    linarith
  · push_cast at h4
    linarith

theorem cor_haemers_le_flags_all (K : Type) [Field K] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} {J : Finset ℕ} (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n)
    (fl : V → FlagPair K n J)
    (hshare : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ a ∈ J, ∃ a' ∈ J, (fl v).P a = (fl u).Q a')
    (hβpos : 0 < centeredSumProbability n J) :
    fractionalHaemers G K ≤ (centeredSumProbability n J)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hJe : J = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
      have := hJ a ha
      omega
    subst hJe
    have hcard : (thresholdWords 0 0 ∅).card = 1 := by decide
    have h := haemers_le_of_flags_words K G hJ fl hshare 0 (by rw [hcard]; norm_num)
    rw [hcard] at h
    rw [centeredSumProbability_empty, inv_one]
    simpa using h
  · exact cor_haemers_le_flags K G hn hJ fl hshare hβpos

theorem card_thresholdWords_one {n : ℕ} {J : Finset ℕ} (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n) :
    (thresholdWords n 1 J).card = (insert n J).min' (Finset.insert_nonempty n J) := by
  set m := (insert n J).min' (Finset.insert_nonempty n J) with hmdef
  have hm : m ≤ n := Finset.min'_le _ _ (Finset.mem_insert_self n J)
  have hmJ : ∀ a ∈ J, m ≤ a := fun a ha => Finset.min'_le _ _ (Finset.mem_insert_of_mem ha)
  have hmem : m ∈ insert n J := Finset.min'_mem _ _
  have hc : ∀ (w : Fin 1 → Fin n) (a : ℕ),
      lowerCount w a = if (w 0).val < a then 1 else 0 := by
    intro w a
    unfold lowerCount
    split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext t
      rw [Fin.fin_one_eq_zero t]
      simp [h]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      rwa [Fin.fin_one_eq_zero t]
  have hiff : ∀ w : Fin 1 → Fin n, w ∈ thresholdWords n 1 J ↔ (w 0).val < m := by
    intro w
    simp only [thresholdWords, Finset.mem_filter, Finset.mem_univ, true_and, hc]
    constructor
    · intro h
      rcases Finset.mem_insert.mp hmem with hmn | hmJ'
      · rw [hmn]
        exact (w 0).isLt
      · have := h m hmJ'
        split_ifs at this with h'
        · exact h'
        · omega
    · intro h a ha
      have h' : (w 0).val < a := lt_of_lt_of_le h (hmJ a ha)
      rw [ite_eq_left h']
      have := (hJ a ha).2
      omega
  have hmap : (Finset.univ.filter fun k : Fin n => k.val < m).map
      ⟨fun k : Fin n => fun _ : Fin 1 => k, fun k k' e => congrFun e 0⟩ =
      thresholdWords n 1 J := by
    ext w
    rw [Finset.mem_map, hiff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (Finset.mem_filter.mp hk).2
    · intro h
      refine ⟨w 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
      funext t
      rw [Fin.fin_one_eq_zero t]
      rfl
  rw [← hmap, Finset.card_map, card_filter_val_lt hm]

theorem rank_ge_one_letter (K : Type) [Field K] (m p : ℕ) (n : Fin p → ℕ) (J : Fin p → Finset ℕ)
    (hJ : ∀ c, ∀ a ∈ J c, 1 ≤ a ∧ a < n c) (fl : Fin m → (c : Fin p) → FlagPair K (n c) (J c))
    (b : Fin m → ℕ) (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K)
    (hunit : ∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i)))
    (hsupp : ∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ J c, ∃ a' ∈ J c, (fl j c).P a = (fl i c).Q a') :
    (∑ i, b i) * ∏ c, (insert (n c) (J c)).min' (Finset.insert_nonempty _ _) ≤
      M.rank * ∏ c, n c := by
  have h := sum_mul_prod_card_le hJ fl M hunit hsupp 1
  simp only [pow_one] at h
  rwa [Finset.prod_congr rfl fun c _ => card_thresholdWords_one (hJ c)] at h

theorem rank_ge_central_one_letter (K : Type) [Field K] (m p : ℕ) (n : Fin p → ℕ)
    (hn : ∀ c, 2 ≤ n c) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (fl : Fin m → (c : Fin p) → FlagPair K (n c)
      ((Finset.Icc 1 (n c - 1)).filter fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c))
    (b : Fin m → ℕ) (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K)
    (hunit : ∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i)))
    (hsupp : ∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ (Finset.Icc 1 (n c - 1)).filter
          (fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c),
        ∃ a' ∈ (Finset.Icc 1 (n c - 1)).filter
          (fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c),
        (fl j c).P a = (fl i c).Q a') :
    δ ^ p * (∑ i, (b i : ℝ)) ≤ M.rank := by
  have hJ : ∀ c, ∀ a ∈ (Finset.Icc 1 (n c - 1)).filter
      (fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c), 1 ≤ a ∧ a < n c := by
    intro c a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    have := hn c
    omega
  have h := rank_ge_one_letter K m p n _ hJ fl b M hunit hsupp
  have hq : ∀ c, δ * (n c : ℝ) ≤ (((insert (n c) ((Finset.Icc 1 (n c - 1)).filter
      fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c)).min'
        (Finset.insert_nonempty _ _) : ℕ) : ℝ) := by
    intro c
    have hmem := Finset.min'_mem (insert (n c) ((Finset.Icc 1 (n c - 1)).filter
      fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c)) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · rw [h1]
      have : (0 : ℝ) ≤ n c := Nat.cast_nonneg _
      nlinarith
    · exact (Finset.mem_filter.mp h1).2.1
  have hprod : δ ^ p * ∏ c, (n c : ℝ) ≤ ∏ c, (((insert (n c) ((Finset.Icc 1 (n c - 1)).filter
      fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c)).min'
        (Finset.insert_nonempty _ _) : ℕ) : ℝ) := by
    have hδp : δ ^ p = ∏ _c : Fin p, δ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hδp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun c _ => by positivity) fun c _ => hq c
  have hnpos : (0 : ℝ) < ∏ c, (n c : ℝ) :=
    Finset.prod_pos fun c _ => by have := hn c; positivity
  have hcast : (∑ i, (b i : ℝ)) * ∏ c, (((insert (n c) ((Finset.Icc 1 (n c - 1)).filter
      fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c)).min'
        (Finset.insert_nonempty _ _) : ℕ) : ℝ) ≤ (M.rank : ℝ) * ∏ c, (n c : ℝ) := by
    exact_mod_cast h
  refine le_of_mul_le_mul_right ?_ hnpos
  calc δ ^ p * (∑ i, (b i : ℝ)) * ∏ c, (n c : ℝ) =
        (∑ i, (b i : ℝ)) * (δ ^ p * ∏ c, (n c : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)
    _ ≤ _ := hcast

def restrictFlag {K : Type} [Field K] {n : ℕ} {J J' : Finset ℕ} (fl : FlagPair K n J)
    (h : J' ⊆ J) : FlagPair K n J' where
  P := fl.P
  Q := fl.Q
  finrank_P a ha := fl.finrank_P a (h ha)
  finrank_Q a ha := fl.finrank_Q a (h ha)
  isCompl a ha := fl.isCompl a (h ha)
  mono_P a ha a' ha' haa' := fl.mono_P a (h ha) a' (h ha') haa'
  anti_Q a ha a' ha' haa' := fl.anti_Q a (h ha) a' (h ha') haa'

def pairedLevels (n : ℕ) (J : Finset ℕ) : Finset ℕ := J.filter fun a => n - a ∈ J

theorem rank_ge_paired_levels (K : Type) [Field K] (m p : ℕ) (n : Fin p → ℕ)
    (J : Fin p → Finset ℕ) (hJ : ∀ c, 2 ≤ n c ∧ ∀ a ∈ J c, 1 ≤ a ∧ a < n c)
    (fl : Fin m → (c : Fin p) → FlagPair K (n c) (J c)) (b : Fin m → ℕ)
    (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K)
    (hunit : ∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i)))
    (hsupp : ∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ J c, ∃ a' ∈ J c, (fl j c).P a = (fl i c).Q a') :
    (∏ c, centeredSumProbability (n c) (pairedLevels (n c) (J c))) * (∑ i, (b i : ℝ)) ≤
        M.rank ∧
      (∑ i, b i) * ∏ c, (insert (n c) (pairedLevels (n c) (J c))).min'
        (Finset.insert_nonempty _ _) ≤ M.rank * ∏ c, n c := by
  have hsub : ∀ c, pairedLevels (n c) (J c) ⊆ J c := fun c => Finset.filter_subset _ _
  have hJ' : ∀ c, 2 ≤ n c ∧ ∀ a ∈ pairedLevels (n c) (J c), 1 ≤ a ∧ a < n c :=
    fun c => ⟨(hJ c).1, fun a ha => (hJ c).2 a (hsub c ha)⟩
  have hsupp' : ∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ pairedLevels (n c) (J c), ∃ a' ∈ pairedLevels (n c) (J c),
        (restrictFlag (fl j c) (hsub c)).P a = (restrictFlag (fl i c) (hsub c)).Q a' := by
    intro i j hij hne
    obtain ⟨c, a, ha, a', ha', hP⟩ := hsupp i j hij hne
    have hsum := add_eq_of_P_eq_Q (fl i c) (fl j c) ha ha' (hJ c).2 hP
    refine ⟨c, a, Finset.mem_filter.mpr ⟨ha, ?_⟩, a', Finset.mem_filter.mpr ⟨ha', ?_⟩, hP⟩
    · rwa [show n c - a = a' by omega]
    · rwa [show n c - a' = a by omega]
  exact ⟨thm_flag_chain.1 K m p n (fun c => pairedLevels (n c) (J c)) hJ'
      (fun i c => restrictFlag (fl i c) (hsub c)) b M hunit hsupp',
    rank_ge_one_letter K m p n (fun c => pairedLevels (n c) (J c)) (fun c => (hJ' c).2)
      (fun i c => restrictFlag (fl i c) (hsub c)) b M hunit hsupp'⟩

end P0043
