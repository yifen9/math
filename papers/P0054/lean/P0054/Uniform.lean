module

public import B0165

@[expose] public section

namespace P0054

open B0165 Finset Real

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ}
  {Ω S T : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}

theorem cor_uniform_entropies (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    condEntropy μ Y X = log d₁ ∧ condEntropy μ X Y = log d₂ ∧
      mutualInfo μ X Y = log (Fintype.card L * Fintype.card R / edgeCount E) := by
  obtain ⟨hm, hn, hd1, hd2, hN⟩ := hE.pos_facts hb hμ
  have hN1 := edgeCount_of_isBiregular hb
  have hN2 := edgeCount_of_isBiregular' hb
  have hXY := hE.entropy_pair hμ
  have hX := hE.entropy_fst hμ hb
  have hY := hE.entropy_snd hμ hb
  refine ⟨?_, ?_, ?_⟩
  · rw [condEntropy, entropy_pair_comm hμ.1 Y X, hXY, hX, hN1, log_mul hm.ne' hd1.ne']
    ring
  · rw [condEntropy, hXY, hY, hN2, log_mul hn.ne' hd2.ne']
    ring
  · rw [mutualInfo, hXY, hX, hY, log_div (mul_pos hm hn).ne' hN.ne', log_mul hm.ne' hn.ne']

theorem sum_centered_row_sq (hb : IsBiregular E d₁ d₂) (hm : (0 : ℝ) < Fintype.card L)
    (x : L) :
    ∑ y, centered E d₂ x y ^ 2 = d₁ * (1 - d₂ / Fintype.card L) := by
  have hN1 := edgeCount_of_isBiregular hb
  have hN2 := edgeCount_of_isBiregular' hb
  have hm' := hm.ne'
  have hnρ : (Fintype.card R : ℝ) * ((d₂ : ℝ) / Fintype.card L) = d₁ := by
    field_simp
    linarith
  have e : ∀ y, centered E d₂ x y ^ 2 = biadjacency E x y * (1 - 2 * ((d₂ : ℝ) /
      Fintype.card L)) + ((d₂ : ℝ) / Fintype.card L) ^ 2 := by
    intro y
    have h := biadjacency_mul_self E x y
    simp only [centered]
    linear_combination h
  rw [sum_congr rfl fun y _ => e y, sum_add_distrib, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul, sum_biadjacency_right, hb.1 x]
  linear_combination ((d₂ : ℝ) / Fintype.card L) * hnρ

theorem sum_centered_col_sq (hb : IsBiregular E d₁ d₂) (hm : (0 : ℝ) < Fintype.card L)
    (y : R) :
    ∑ x, centered E d₂ x y ^ 2 = d₂ * (1 - d₂ / Fintype.card L) := by
  have hm' := hm.ne'
  have hmρ : (Fintype.card L : ℝ) * ((d₂ : ℝ) / Fintype.card L) = d₂ := by
    field_simp
  have e : ∀ x, centered E d₂ x y ^ 2 = biadjacency E x y * (1 - 2 * ((d₂ : ℝ) /
      Fintype.card L)) + ((d₂ : ℝ) / Fintype.card L) ^ 2 := by
    intro x
    have h := biadjacency_mul_self E x y
    simp only [centered]
    linear_combination h
  rw [sum_congr rfl fun x _ => e x, sum_add_distrib, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul, sum_biadjacency_left, hb.2 y]
  linear_combination ((d₂ : ℝ) / Fintype.card L) * hmρ

theorem row_le_singularValue (hb : IsBiregular E d₁ d₂) (x : L) :
    ∑ y, centered E d₂ x y ^ 2 ≤ singularValue E 1 ^ 2 := by
  classical
  have h : ∑ y, (∑ x', centered E d₂ x' y * (if x' = x then (1 : ℝ) else 0)) ^ 2 ≤
      singularValue E 1 ^ 2 * ∑ x', (if x' = x then (1 : ℝ) else 0) ^ 2 :=
    centered_sq_le hb _
  have h1 : ∀ y, ∑ x', centered E d₂ x' y * (if x' = x then (1 : ℝ) else 0) =
      centered E d₂ x y := by
    intro y
    rw [Fintype.sum_eq_single x fun x' hx' => by simp [hx']]
    simp
  have h2 : ∑ x', (if x' = x then (1 : ℝ) else 0) ^ 2 = 1 := by
    rw [Fintype.sum_eq_single x fun x' hx' => by simp [hx']]
    simp
  simp only [h1, h2, mul_one] at h
  exact h

theorem col_le_singularValue (hb : IsBiregular E d₁ d₂) (y : R) :
    ∑ x, centered E d₂ x y ^ 2 ≤ singularValue E 1 ^ 2 := by
  classical
  have h : |∑ x, ∑ y', centered E d₂ x y' * centered E d₂ x y *
        (if y' = y then (1 : ℝ) else 0)| ≤
      singularValue E 1 * √(∑ x, centered E d₂ x y ^ 2) *
        √(∑ y', (if y' = y then (1 : ℝ) else 0) ^ 2) :=
    abs_sum_centered_le hb _ _
  have h1 : ∀ x, ∑ y', centered E d₂ x y' * centered E d₂ x y *
      (if y' = y then (1 : ℝ) else 0) = centered E d₂ x y ^ 2 := by
    intro x
    rw [Fintype.sum_eq_single y fun y' hy' => by simp [hy']]
    simp [sq]
  have h2 : ∑ y', (if y' = y then (1 : ℝ) else 0) ^ 2 = 1 := by
    rw [Fintype.sum_eq_single y fun y' hy' => by simp [hy']]
    simp
  simp only [h1, h2, sqrt_one, mul_one] at h
  set c := ∑ x, centered E d₂ x y ^ 2
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ => sq_nonneg _
  have hl : 0 ≤ singularValue E 1 := (gramMap E).singularValues_nonneg 1
  have ht := sq_sqrt hc0
  have ht0 := sqrt_nonneg c
  rw [abs_of_nonneg hc0] at h
  rcases ht0.eq_or_lt with h0 | hpos
  · rw [← ht, ← h0, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have : √c ≤ singularValue E 1 := by nlinarith
    rw [← ht]
    exact pow_le_pow_left₀ ht0 this 2

theorem exp_neg_mutualInfo (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    exp (-mutualInfo μ X Y) = d₂ / Fintype.card L := by
  obtain ⟨hm, hn, -, hd2, hN⟩ := hE.pos_facts hb hμ
  rw [(cor_uniform_entropies hb hμ hE).2.2, ← log_inv,
    Real.exp_log (inv_pos.2 (div_pos (mul_pos hm hn) hN)), edgeCount_of_isBiregular' hb]
  have := hm.ne'
  have := hn.ne'
  have := hd2.ne'
  field_simp

theorem cor_spectral_lower (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    (1 - exp (-mutualInfo μ X Y)) * max (d₁ : ℝ) (d₂ : ℝ) ≤ singularValue E 1 ^ 2 := by
  obtain ⟨hm, -, -, -, -⟩ := hE.pos_facts hb hμ
  rw [exp_neg_mutualInfo hb hμ hE]
  obtain ⟨x₀⟩ : Nonempty L := Fintype.card_pos_iff.1 (by exact_mod_cast hm)
  obtain ⟨y₀⟩ : Nonempty R := ⟨Y (exists_pos_of_isLaw hμ).choose⟩
  have h1 := row_le_singularValue hb x₀
  have h2 := col_le_singularValue hb y₀
  rw [sum_centered_row_sq hb hm] at h1
  rw [sum_centered_col_sq hb hm] at h2
  rcases le_total (d₁ : ℝ) d₂ with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

omit [Fintype L] [Fintype R] in
theorem cor_deficit_le_info (hμ : IsLaw μ) (A : Ω → S) (B : Ω → T) :
    ingletonDeficit μ X Y A B ≤ mutualInfo μ X Y := by
  have h1 := condMutualInfo_nonneg hμ X Y A
  have h2 := condMutualInfo_nonneg hμ X Y B
  have h3 := mutualInfo_nonneg hμ A B
  unfold ingletonDeficit
  linarith

theorem singularValue_zero_le_max (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    0 < singularValue E 0 ∧ singularValue E 0 ≤ max (d₁ : ℝ) (d₂ : ℝ) := by
  obtain ⟨hm, -, hd1, hd2, -⟩ := hE.pos_facts hb hμ
  have : Nonempty L := Fintype.card_pos_iff.1 (by exact_mod_cast hm)
  have hsq := singularValue_zero_sq hb
  have h0 : 0 ≤ singularValue E 0 := (gramMap E).singularValues_nonneg 0
  have hM1 : (d₁ : ℝ) ≤ max (d₁ : ℝ) d₂ := le_max_left _ _
  have hM2 : (d₂ : ℝ) ≤ max (d₁ : ℝ) d₂ := le_max_right _ _
  have hM0 : (0 : ℝ) ≤ max (d₁ : ℝ) d₂ := le_trans (Nat.cast_nonneg _) hM1
  have hMM : (d₁ : ℝ) * d₂ ≤ max (d₁ : ℝ) d₂ * max (d₁ : ℝ) d₂ :=
    mul_le_mul hM1 hM2 (Nat.cast_nonneg _) hM0
  refine ⟨?_, ?_⟩
  · rcases h0.eq_or_lt with h | h
    · rw [← h] at hsq
      nlinarith
    · exact h
  · nlinarith

theorem cor_unclipped (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    (A : Ω → S) (B : Ω → T) (hI : 0 < mutualInfo μ X Y) :
    0 < singularValue E 1 ∧
    ingletonDeficit μ X Y A B ≤
      min (mutualInfo μ X Y) (log (singularValue E 1 ^ 2 / singularValue E 0) -
        log (1 - exp (-mutualInfo μ X Y)) + 64) := by
  have hlow := cor_spectral_lower hb hμ hE
  obtain ⟨hl0, hlM⟩ := singularValue_zero_le_max hb hμ hE
  have hc : 0 < 1 - exp (-mutualInfo μ X Y) := by
    have : exp (-mutualInfo μ X Y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hc1 : 1 - exp (-mutualInfo μ X Y) ≤ 1 := by
    have := Real.exp_pos (-mutualInfo μ X Y)
    linarith
  set c := 1 - exp (-mutualInfo μ X Y)
  have hcl : c * singularValue E 0 ≤ singularValue E 1 ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hlM hc.le) hlow
  have hs2 : 0 < singularValue E 1 ^ 2 := lt_of_lt_of_le (mul_pos hc hl0) hcl
  have hs1 : 0 < singularValue E 1 := by
    have h0 : 0 ≤ singularValue E 1 := (gramMap E).singularValues_nonneg 1
    rcases h0.eq_or_lt with h | h
    · rw [← h] at hs2
      norm_num at hs2
    · exact h
  refine ⟨hs1, le_min (cor_deficit_le_info hμ A B) ?_⟩
  have hI1 := R0409 E d₁ d₂ hb μ X Y A B hμ hE
  have hr : 0 < singularValue E 1 ^ 2 / singularValue E 0 := div_pos hs2 hl0
  have hmax : max 1 (singularValue E 1 ^ 2 / singularValue E 0) ≤
      singularValue E 1 ^ 2 / singularValue E 0 / c := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hc, one_mul, le_div_iff₀ hl0]
      exact hcl
    · exact le_div_self hr.le hc hc1
  have hlog := log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [log_div hr.ne' hc.ne'] at hlog
  linarith

theorem cor_unclipped_threshold (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (A : Ω → S) (B : Ω → T) {ε : ℝ} (hε : 0 < ε)
    (hI : ε ≤ mutualInfo μ X Y) :
    ingletonDeficit μ X Y A B ≤
      log (singularValue E 1 ^ 2 / singularValue E 0) + (64 - log (1 - exp (-ε))) := by
  have h := (cor_unclipped hb hμ hE A B (hε.trans_le hI)).2
  have h1 : 0 < 1 - exp (-ε) := by
    have : exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h2 : log (1 - exp (-ε)) ≤ log (1 - exp (-mutualInfo μ X Y)) :=
    log_le_log h1 (by linarith [Real.exp_le_exp.2 (neg_le_neg hI)])
  have h3 := min_le_right (mutualInfo μ X Y) (log (singularValue E 1 ^ 2 / singularValue E 0) -
    log (1 - exp (-mutualInfo μ X Y)) + 64)
  linarith

end

end P0054
