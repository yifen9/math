module

public import P0043.Theorems

@[expose] public section

namespace P0043

open B0114 Matrix Filter Topology

theorem haemers_le_of_flags_words (K : Type) [Field K] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} {J : Finset ℕ} (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n)
    (fl : V → FlagPair K n J)
    (hshare : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ a ∈ J, ∃ a' ∈ J, (fl v).P a = (fl u).Q a')
    (l : ℕ) (hpos : 0 < (thresholdWords n l J).card) :
    fractionalHaemers G K ≤ (n : ℝ) ^ l / (thresholdWords n l J).card := by
  set W := thresholdWords n l J
  set d : ℕ+ := ⟨W.card, hpos⟩
  let e : Fin d → (Fin l → Fin n) := fun i => (W.equivFin.symm i).1
  have he : ∀ i, e i ∈ W := fun i => (W.equivFin.symm i).2
  have he_inj : Function.Injective e := fun i j hij =>
    W.equivFin.symm.injective (Subtype.ext hij)
  let T : V → Matrix (Fin l → Fin n) (Fin l → Fin n) K :=
    fun w => piKronecker fun _ : Fin l => adaptedMatrix (fl w)
  have hT : ∀ w, IsUnit (T w) := fun w =>
    isUnit_piKronecker _ fun _ => isUnit_adaptedMatrix _ hJ
  let M : Matrix (V × Fin d) (V × Fin d) K :=
    Matrix.of fun p q => ((T p.1)⁻¹ * T q.1) (e p.2) (e q.2)
  have hM : IsRepresentation G d M := by
    constructor
    · intro v i j
      have h1 : (T v)⁻¹ * T v = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hT v))
      simp only [M, Matrix.of_apply, h1, Matrix.one_apply, he_inj.eq_iff]
    · intro u v huv hadj i j
      obtain ⟨a, ha, a', ha', hP⟩ := hshare u v huv hadj
      exact inv_mul_piKronecker_eq_zero hJ _ _ ha ha' hP (he i) (he j)
  have hrank : M.rank ≤ n ^ l := by
    let A : Matrix (V × Fin d) (Fin l → Fin n) K :=
      Matrix.of fun p ω => (T p.1)⁻¹ (e p.2) ω
    let B : Matrix (Fin l → Fin n) (V × Fin d) K :=
      Matrix.of fun ω q => T q.1 ω (e q.2)
    have hMAB : M = A * B := by
      ext p q
      simp only [M, A, B, Matrix.of_apply, Matrix.mul_apply]
    rw [hMAB]
    refine (rank_mul_le_left A B).trans ((rank_le_card_width A).trans ?_)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hle := fractionalHaemers_le _ d M hM
  have hdc : ((d : ℕ) : ℝ) = (W.card : ℝ) := rfl
  rw [hdc] at hle
  refine hle.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast hrank

theorem cor_haemers_le_flags (K : Type) [Field K] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) {J : Finset ℕ} (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n)
    (fl : V → FlagPair K n J)
    (hshare : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ a ∈ J, ∃ a' ∈ J, (fl v).P a = (fl u).Q a')
    (hβpos : 0 < centeredSumProbability n J) :
    fractionalHaemers G K ≤ (centeredSumProbability n J)⁻¹ := by
  set β := centeredSumProbability n J with hβdef
  have hJ' : ∀ a ∈ J, a ≤ n := fun a ha => (hJ a ha).2.le
  have hbound : ∀ ε : ℝ, 0 < ε → ε < β → fractionalHaemers G K ≤ (β - ε)⁻¹ := by
    intro ε hε hεβ
    obtain ⟨l, hl⟩ := (eventually_lt_card_thresholdWords (n := n) (by omega) J hJ' hε).exists
    have hpos : 0 < β - ε := by linarith
    have hratio : (0 : ℝ) < ((thresholdWords n l J).card : ℝ) / (n : ℝ) ^ l := hpos.trans hl
    have hcard : 0 < (thresholdWords n l J).card := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0, Nat.cast_zero, zero_div] at hratio
      exact lt_irrefl 0 hratio
    calc fractionalHaemers G K ≤ (n : ℝ) ^ l / (thresholdWords n l J).card :=
          haemers_le_of_flags_words K G hJ fl hshare l hcard
      _ = (((thresholdWords n l J).card : ℝ) / (n : ℝ) ^ l)⁻¹ := (inv_div _ _).symm
      _ ≤ (β - ε)⁻¹ := inv_anti₀ hpos hl.le
  have hlim : Tendsto (fun ε : ℝ => (β - ε)⁻¹) (𝓝[>] 0) (𝓝 β⁻¹) := by
    have := ((tendsto_const_nhds (x := β)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))).inv₀
      (by simpa using hβpos.ne')
    simpa using this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds hβpos).filter_mono nhdsWithin_le_nhds] with ε h0 h1
  exact hbound ε h0 h1

theorem cor_haemers_le_complete_flags (K : Type) [Field K] {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (hn : 2 ≤ n)
    (fl : V → FlagPair K n (Finset.Icc 1 (n - 1)))
    (hshare : ∀ u v, u ≠ v → ¬ G.Adj u v →
      ∃ a ∈ Finset.Icc 1 (n - 1), ∃ a' ∈ Finset.Icc 1 (n - 1), (fl v).P a = (fl u).Q a') :
    fractionalHaemers G K ≤ n := by
  have hβ := thm_flag_chain.2.1 n hn
  have hJ : ∀ a ∈ Finset.Icc 1 (n - 1), 1 ≤ a ∧ a < n := fun a ha => by
    rw [Finset.mem_Icc] at ha
    omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := cor_haemers_le_flags K G (by omega) hJ fl hshare (by rw [hβ]; positivity)
  rwa [hβ, one_div, inv_inv] at h

theorem cor_flag_chain_complete (K : Type) [Field K] (m p : ℕ) (n : Fin p → ℕ)
    (hn : ∀ c, 2 ≤ n c) (fl : Fin m → (c : Fin p) → FlagPair K (n c) (Finset.Icc 1 (n c - 1)))
    (b : Fin m → ℕ) (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K)
    (hunit : ∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i)))
    (hsupp : ∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ Finset.Icc 1 (n c - 1), ∃ a' ∈ Finset.Icc 1 (n c - 1),
        (fl j c).P a = (fl i c).Q a') :
    (∑ i, (b i : ℝ)) / ∏ c, (n c : ℝ) ≤ M.rank := by
  have hJ : ∀ c, 2 ≤ n c ∧ ∀ a ∈ Finset.Icc 1 (n c - 1), 1 ≤ a ∧ a < n c := fun c =>
    ⟨hn c, fun a ha => by rw [Finset.mem_Icc] at ha; have := hn c; omega⟩
  have h := thm_flag_chain.1 K m p n (fun c => Finset.Icc 1 (n c - 1)) hJ fl b M hunit hsupp
  have hprod : ∏ c, centeredSumProbability (n c) (Finset.Icc 1 (n c - 1)) =
      (∏ c, (n c : ℝ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [thm_flag_chain.2.1 (n c) (hn c), one_div]
  rw [hprod] at h
  rwa [div_eq_inv_mul]

theorem cor_flag_chain_central (K : Type) [Field K] (m p : ℕ) (n : Fin p → ℕ)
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
    (3 / 4 * (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2)))) ^ p *
        (∑ i, (b i : ℝ)) ≤ M.rank := by
  have hJ : ∀ c, 2 ≤ n c ∧ ∀ a ∈ (Finset.Icc 1 (n c - 1)).filter
      (fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c), 1 ≤ a ∧ a < n c := fun c =>
    ⟨hn c, fun a ha => by
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      obtain ⟨⟨h1, h2⟩, -⟩ := ha
      have := hn c
      omega⟩
  have h := thm_flag_chain.1 K m p n _ hJ fl b M hunit hsupp
  set q := 3 / 4 * (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2)))
  have hq : 0 ≤ q := mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg
  have hprod : q ^ p ≤ ∏ c, centeredSumProbability (n c)
      ((Finset.Icc 1 (n c - 1)).filter
        fun a : ℕ => δ * n c ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 - δ) * n c) := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin p => q)
      (fun _ _ => hq) fun c _ => thm_flag_chain.2.2 δ hδ hδ' (n c) (hn c)
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans h

end P0043
