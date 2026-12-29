module

public import P0057.Theorems

@[expose] public section

namespace P0057

open B0156 Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

lemma exists_sparsifier_of_sample (M : TwoQubitMatrix) (a b ε : ℝ) (hM : M.PosDef)
    (hab : ExtremeEigenvalues M a b) (hε0 : 0 < ε) (hε1 : ε < 1) (H : Finset (Fin n × Fin n))
    (hH : DistinctPairs H) (w₀ : Fin n × Fin n → ℝ) (hw₀ : ∀ T, 0 ≤ w₀ T) (N : ℕ)
    (hNpos : (0 : ℝ) < N)
    (hN : 2 * (Fintype.card (Config n) : ℝ) * Real.exp (-(N * ε ^ 2 / (4 * (b / a)))) < 1) :
    ∃ w, IsSparsifier M H w₀ w ε ∧ supportCard H w ≤ N := by
  obtain ⟨ha, -, hb⟩ := eigen_data hM hab
  obtain ⟨ha1, hb1, -, -⟩ := hab
  set W := ∑ T ∈ H, w₀ T
  by_cases hW : W = 0
  · have hz : ∀ T ∈ H, w₀ T = 0 := (sum_eq_zero_iff_of_nonneg fun T _ => hw₀ T).mp hW
    have h0 : hamiltonian M H w₀ = 0 := hamiltonian_eq_zero M hz
    have h1 : hamiltonian M H (fun _ => 0) = 0 := hamiltonian_eq_zero M fun _ _ => rfl
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
    · rw [h0, h1, smul_zero]
    · rw [h0, h1, smul_zero]
    · simp [supportCard]
  have hWpos : 0 < W := lt_of_le_of_ne (sum_nonneg fun T _ => hw₀ T) (Ne.symm hW)
  set A := hamiltonian M H w₀
  have hAlow : ((W * a : ℝ) : ℂ) • (1 : Operator n) ≤ A :=
    smul_one_le_hamiltonian ha1 H hH w₀ hw₀
  have hWa : 0 < W * a := mul_pos hWpos ha
  have hAh : A.IsHermitian := by
    have h1 := (Matrix.le_iff.mp hAlow).1
    have h2 := (PosSemidef.one.smul (Complex.zero_le_real.mpr hWa.le) :
      (((W * a : ℝ) : ℂ) • (1 : Operator n)).PosSemidef).1
    simpa using h1.add h2
  obtain ⟨C, B, hCA, hCB⟩ := exists_congruence_one hAh hWa hAlow
  set K := b / a
  have hK : 0 < K := div_pos hb ha
  set p : Fin n × Fin n → ℝ := fun T => w₀ T / W
  set Y : Fin n × Fin n → Operator n := fun T => (W : ℂ) • (Cᴴ * localTerm M T.1 T.2 * C)
  have hp : ∀ T ∈ H, 0 ≤ p T := fun T _ => div_nonneg (hw₀ T) hWpos.le
  have hp1 : ∑ T ∈ H, p T = 1 := by
    simp only [p]
    rw [← sum_div]
    exact div_self hW
  have hY : ∀ T ∈ H, (Y T).PosSemidef := fun T hT =>
    ((posSemidef_localTerm hM.posSemidef (hH T hT)).conjTranspose_mul_mul_same C).smul
      (Complex.zero_le_real.mpr hWpos.le)
  have hCC : ((W * a : ℝ) : ℂ) • (Cᴴ * C) ≤ 1 := by
    have h := conj_le_conj hAlow C
    rwa [hCA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
  have hYK : ∀ T ∈ H, Y T ≤ (K : ℂ) • 1 := by
    intro T hT
    have hMT : localTerm M T.1 T.2 ≤ (b : ℂ) • (1 : Operator n) := by
      rw [← localTerm_one (hH T hT), ← localTerm_smul]
      exact localTerm_mono hb1 (hH T hT)
    have h1 := conj_le_conj hMT C
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h1
    calc Y T ≤ (W : ℂ) • ((b : ℂ) • (Cᴴ * C)) := smul_le_smul_of_nonneg_real h1 hWpos.le
      _ = (K : ℂ) • (((W * a : ℝ) : ℂ) • (Cᴴ * C)) := by
          rw [real_smul_smul, real_smul_smul]
          congr 2
          simp only [K]
          field_simp
      _ ≤ (K : ℂ) • 1 := smul_le_smul_of_nonneg_real hCC hK.le
  have hmean : ∑ T ∈ H, (p T : ℂ) • Y T = 1 := by
    calc ∑ T ∈ H, (p T : ℂ) • Y T = ∑ T ∈ H, Cᴴ * ((w₀ T : ℂ) • localTerm M T.1 T.2) * C := by
          refine sum_congr rfl fun T _ => ?_
          simp only [p, Y]
          rw [real_smul_smul, Matrix.mul_smul, Matrix.smul_mul]
          congr 2
          field_simp
      _ = Cᴴ * A * C := by
          rw [← Matrix.sum_mul, ← Matrix.mul_sum]
          rfl
      _ = 1 := hCA
  obtain ⟨s, hs, hlow, hupp⟩ := exists_sample_two_sided hp hp1 hK hY hYK hmean hε0 hε1 N hN
  set c : Fin n × Fin n → ℕ := fun T => (univ.filter fun k => s k = T).card
  set w : Fin n × Fin n → ℝ := fun T => W / N * c T
  set Msum := ∑ k, localTerm M (s k).1 (s k).2
  have hfib : ∑ T ∈ H, ((c T : ℕ) : ℂ) • localTerm M T.1 T.2 = Msum := by
    simp only [Msum]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := H) (g := s) (fun k _ => hs k)
      (f := fun k => localTerm M (s k).1 (s k).2)]
    refine sum_congr rfl fun T _ => ?_
    show ((univ.filter fun k => s k = T).card : ℂ) • localTerm M T.1 T.2 = _
    rw [Nat.cast_smul_eq_nsmul, ← sum_const]
    exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
  have hham : hamiltonian M H w = ((W / N : ℝ) : ℂ) • Msum := by
    rw [hamiltonian, ← hfib, smul_sum]
    refine sum_congr rfl fun T _ => ?_
    simp only [w]
    rw [Complex.ofReal_mul, mul_smul, Complex.ofReal_natCast]
  have hYsum : ∑ k, Y (s k) = (W : ℂ) • (Cᴴ * Msum * C) := by
    simp only [Y, Msum]
    rw [← smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hBA : Bᴴ * B = A := by
    have h := conj_conj_cancel hCB A
    rwa [hCA, Matrix.mul_one] at h
  have hconj : ∀ t : ℝ, Bᴴ * ((t : ℂ) • (1 : Operator n)) * B = (t : ℂ) • A := by
    intro t
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hBA]
  have hconjY : Bᴴ * (∑ k, Y (s k)) * B = (W : ℂ) • Msum := by
    rw [hYsum, Matrix.mul_smul, Matrix.smul_mul, conj_conj_cancel hCB]
  have h1 := conj_le_conj hlow B
  rw [hconj, hconjY] at h1
  have h2 := conj_le_conj hupp B
  rw [hconj, hconjY] at h2
  have hNinv : 0 ≤ 1 / (N : ℝ) := by positivity
  have hwN : ((W / N : ℝ) : ℂ) • Msum = ((1 / N : ℝ) : ℂ) • ((W : ℂ) • Msum) := by
    rw [real_smul_smul]
    congr 2
    ring
  refine ⟨w, ⟨fun T => mul_nonneg (div_nonneg hWpos.le hNpos.le) (Nat.cast_nonneg _),
    fun T hT => ?_, ?_, ?_⟩, ?_⟩
  · simp only [w, c]
    have : (univ.filter fun k => s k = T) = ∅ := by
      rw [filter_eq_empty_iff]
      intro k _ hk
      exact hT (hk ▸ hs k)
    rw [this, card_empty, Nat.cast_zero, mul_zero]
  · rw [hham, hwN]
    calc ((1 - ε : ℝ) : ℂ) • A = ((1 / N : ℝ) : ℂ) • ((((1 - ε) * N : ℝ) : ℂ) • A) := by
          rw [real_smul_smul]
          congr 2
          field_simp
      _ ≤ ((1 / N : ℝ) : ℂ) • ((W : ℂ) • Msum) := smul_le_smul_of_nonneg_real h1 hNinv
  · rw [hham, hwN]
    calc ((1 / N : ℝ) : ℂ) • ((W : ℂ) • Msum)
        ≤ ((1 / N : ℝ) : ℂ) • ((((1 + ε) * N : ℝ) : ℂ) • A) :=
          smul_le_smul_of_nonneg_real h2 hNinv
      _ = ((1 + ε : ℝ) : ℂ) • A := by
          rw [real_smul_smul]
          congr 2
          field_simp
  · have hsub : H.filter (fun T => w T ≠ 0) ⊆ univ.image s := by
      intro T hT
      rw [mem_filter] at hT
      rw [mem_image]
      by_contra hc
      push Not at hc
      apply hT.2
      simp only [w, c]
      have : (univ.filter fun k => s k = T) = ∅ := by
        rw [filter_eq_empty_iff]
        intro k _ hk
        exact hc k (mem_univ k) hk
      rw [this, card_empty, Nat.cast_zero, mul_zero]
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))

theorem cor_full_rank (M : TwoQubitMatrix) (a b ε : ℝ) (hM : M.PosDef)
    (hab : ExtremeEigenvalues M a b) (hε0 : 0 < ε) (hε1 : ε < 1) (H : Finset (Fin n × Fin n))
    (hH : DistinctPairs H) (w₀ : Fin n × Fin n → ℝ) (hw₀ : ∀ T, 0 ≤ w₀ T) :
    ∃ w, IsSparsifier M H w₀ w ε ∧
      supportCard H w ≤ ⌊4 * Real.log 2 * (b / a) * (n + 1) / ε ^ 2⌋₊ + 1 := by
  obtain ⟨ha, -, hb⟩ := eigen_data hM hab
  have hK : 0 < b / a := div_pos hb ha
  set x := 4 * Real.log 2 * (b / a) * (n + 1) / ε ^ 2 with hx
  have hNx : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one x
  have hNpos : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
  refine exists_sparsifier_of_sample M a b ε hM hab hε0 hε1 H hH w₀ hw₀ _ hNpos ?_
  rw [Fintype.card_finset, Fintype.card_fin]
  set N : ℝ := ((⌊x⌋₊ + 1 : ℕ) : ℝ)
  have h2 : 2 * ((2 ^ n : ℕ) : ℝ) = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos, pow_succ]
    push_cast
    ring
  rw [h2, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
  have hxe : x * ε ^ 2 = 4 * (b / a) * (((n + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [hx, div_mul_cancel₀ _ (pow_ne_zero 2 hε0.ne')]
    push_cast
    ring
  have h3 : ((n + 1 : ℕ) : ℝ) * Real.log 2 < N * ε ^ 2 / (4 * (b / a)) := by
    rw [lt_div_iff₀ (mul_pos (by norm_num) hK)]
    nlinarith [mul_lt_mul_of_pos_right hNx (pow_pos hε0 2)]
  linarith

end P0057
