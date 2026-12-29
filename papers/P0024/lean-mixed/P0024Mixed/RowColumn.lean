module

public import B0157.KroneckerVariance

public section

namespace P0024Mixed

open Finset Matrix B0061

theorem gainVar_row_column_eq {K : Type*} [Field K] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (P : Matrix ι₁ ι₁ K) (Q : Matrix ι₂ ι₂ K) (s t : ℝ) :
    (∑ i, ∑ y, bern s univ (fun S : Finset (ι₁ × ι₂) =>
        (marginalGain Q t y (rowSlice S i) - marginalGain P t i (colSlice S y)) ^ 2)) /
      ((Fintype.card ι₁ : ℝ) * Fintype.card ι₂) =
      gainVar Q s t + gainVar P s t + (meanGain Q s t - meanGain P s t) ^ 2 := by
  have hn₁ : (Fintype.card ι₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hn₂ : (Fintype.card ι₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hpair : ∀ (i : ι₁) (y : ι₂), bern s univ (fun S : Finset (ι₁ × ι₂) =>
      (marginalGain Q t y (rowSlice S i) - marginalGain P t i (colSlice S y)) ^ 2) =
      bern s univ (fun S => marginalGain Q t y S ^ 2) +
        bern s univ (fun S => marginalGain P t i S ^ 2) -
        2 * (bern s univ (marginalGain Q t y) * bern s univ (marginalGain P t i)) := by
    intro i y
    have e : ∀ S ⊆ (univ : Finset (ι₁ × ι₂)),
        (marginalGain Q t y (rowSlice S i) - marginalGain P t i (colSlice S y)) ^ 2 =
        marginalGain Q t y (rowSlice S i) ^ 2 + marginalGain P t i (colSlice S y) ^ 2 -
          2 * (marginalGain Q t y (rowSlice S i) * marginalGain P t i (colSlice S y)) :=
      fun S _ => by ring
    rw [bern_congr e, bern_sub, bern_add, bern_const_mul, B0157.bern_marginalGain_mul_slice,
      bern_rowSlice s i (fun S' => marginalGain Q t y S' ^ 2),
      bern_colSlice s y (fun S' => marginalGain P t i S' ^ 2)]
  simp only [hpair]
  obtain ⟨AQ, hAQ⟩ : ∃ AQ : ι₂ → ℝ, ∀ y, AQ y = bern s univ (fun S => marginalGain Q t y S ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨BQ, hBQ⟩ : ∃ BQ : ι₂ → ℝ, ∀ y, BQ y = bern s univ (marginalGain Q t y) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨AP, hAP⟩ : ∃ AP : ι₁ → ℝ, ∀ i, AP i = bern s univ (fun S => marginalGain P t i S ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨BP, hBP⟩ : ∃ BP : ι₁ → ℝ, ∀ i, BP i = bern s univ (marginalGain P t i) :=
    ⟨_, fun _ => rfl⟩
  have hq : gainVar Q s t = (∑ y, AQ y) / Fintype.card ι₂ -
      ((∑ y, BQ y) / Fintype.card ι₂) ^ 2 := by
    unfold gainVar meanGain
    simp only [hAQ, hBQ]
  have hp : gainVar P s t = (∑ i, AP i) / Fintype.card ι₁ -
      ((∑ i, BP i) / Fintype.card ι₁) ^ 2 := by
    unfold gainVar meanGain
    simp only [hAP, hBP]
  have mq : meanGain Q s t = (∑ y, BQ y) / Fintype.card ι₂ := by
    unfold meanGain
    simp only [hBQ]
  have mp : meanGain P s t = (∑ i, BP i) / Fintype.card ι₁ := by
    unfold meanGain
    simp only [hBP]
  rw [hq, hp, mq, mp]
  simp only [← hAQ, ← hBQ, ← hAP, ← hBP]
  have hin : ∀ i, ∑ y, (AQ y + AP i - 2 * (BQ y * BP i)) =
      (∑ y, AQ y) + Fintype.card ι₂ * AP i - 2 * ((∑ y, BQ y) * BP i) := fun i => by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hin]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp
  ring

end P0024Mixed
