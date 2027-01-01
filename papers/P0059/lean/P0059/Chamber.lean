module

public import P0059.Theorems

@[expose] public section

namespace P0059

open B0172

def Chamber (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1 ∧
  0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2 ∧
  0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0 ∧
  1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) ≤
    1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0) ∧
  1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) ≤
    1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0) +
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) ∧
  1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0) ≤
    1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2)

def chamberFamily (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + t, -t, t; -t, 1 + t, t; t, t, 1 - t]

theorem chamber_of_entry_le {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ 1 / 10) : Chamber B := by
  have e00 := abs_le.1 (by simpa using hε 0 0)
  have e11 := abs_le.1 (by simpa using hε 1 1)
  have e22 := abs_le.1 (by simpa using hε 2 2)
  have e01 := abs_le.1 (by simpa using hε 0 1)
  have e12 := abs_le.1 (by simpa using hε 1 2)
  have e20 := abs_le.1 (by simpa using hε 2 0)
  have hb : 2 - 4 / 10 ≤ sqDist B 0 1 ∧ sqDist B 0 1 ≤ 2 + 4 / 10 ∧
      2 - 4 / 10 ≤ sqDist B 1 2 ∧ sqDist B 1 2 ≤ 2 + 4 / 10 ∧
      2 - 4 / 10 ≤ sqDist B 2 0 ∧ sqDist B 2 0 ≤ 2 + 4 / 10 := by
    simp only [sqDist]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [e00.1, e00.2, e11.1, e11.2, e22.1, e22.2,
      e01.1, e01.2, e12.1, e12.2, e20.1, e20.2]
  have c₁ : 6 / 5 ≤ sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 := by
    simp only [sqDist]
    linarith [e00.1, e00.2, e11.1, e11.2, e22.1, e22.2, e01.1, e01.2, e12.1, e12.2, e20.1, e20.2]
  have c₂ : 6 / 5 ≤ sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 := by
    simp only [sqDist]
    linarith [e00.1, e00.2, e11.1, e11.2, e22.1, e22.2, e01.1, e01.2, e12.1, e12.2, e20.1, e20.2]
  have c₃ : 6 / 5 ≤ sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 := by
    simp only [sqDist]
    linarith [e00.1, e00.2, e11.1, e11.2, e22.1, e22.2, e01.1, e01.2, e12.1, e12.2, e20.1, e20.2]
  obtain ⟨a1, a2, b1, b2, d1, d2⟩ := hb
  unfold Chamber
  rw [show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1 =
      sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 by ring,
    show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2 =
      sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 by ring,
    show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0 =
      sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 by ring]
  have p₁ : 0 < sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 := by linarith
  have p₂ : 0 < sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 := by linarith
  have p₃ : 0 < sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 := by linarith
  exact ⟨p₁, p₂, p₃,
    one_div_le_add_one_div (s := sqDist B 0 1) p₁ p₂ p₃ (by ring) (by linarith),
    one_div_le_add_one_div (s := sqDist B 1 2) p₂ p₃ p₁ (by ring) (by linarith),
    one_div_le_add_one_div (s := sqDist B 2 0) p₃ p₁ p₂ (by ring) (by linarith)⟩

open Matrix in
theorem chamberFamily_posSemidef {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) :
    (chamberFamily t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [chamberFamily]
  · have e : star x ⬝ᵥ (chamberFamily t *ᵥ x) =
        (1 + 2 * t) * (x 0 - x 1) ^ 2 / 2 + (x 0 + x 1 + 2 * t * x 2) ^ 2 / 2 +
          (1 - t - 2 * t ^ 2) * x 2 ^ 2 := by
      simp [chamberFamily, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [e]
    have h1 : 0 ≤ 1 - t - 2 * t ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 + 2 * t := by linarith
    exact add_nonneg (add_nonneg (div_nonneg (mul_nonneg h2 (sq_nonneg _)) (by norm_num))
      (div_nonneg (sq_nonneg _) (by norm_num))) (mul_nonneg h1 (sq_nonneg _))

theorem chamberFamily_entry {t : ℝ} (ht0 : 0 ≤ t) (i j : Fin 3) :
    |chamberFamily t i j - if i = j then 1 else 0| = t := by
  fin_cases i <;> fin_cases j <;> simp [chamberFamily, abs_of_nonneg ht0]

theorem not_chamber_chamberFamily {t : ℝ} (ht : 1 / 10 < t) : ¬ Chamber (chamberFamily t) := by
  rintro ⟨h₁, -, -, h₄, -, -⟩
  have s01 : sqDist (chamberFamily t) 0 1 = 2 + 4 * t := by
    simp [sqDist, chamberFamily]
    ring
  have s12 : sqDist (chamberFamily t) 1 2 = 2 - 2 * t := by
    simp [sqDist, chamberFamily]
    ring
  have s20 : sqDist (chamberFamily t) 2 0 = 2 - 2 * t := by
    simp [sqDist, chamberFamily]
    ring
  rw [s01, s12, s20] at h₁ h₄
  have hp : 0 < 2 - 8 * t := by linarith
  have hq : 0 < 2 + 4 * t := by linarith
  rw [show 2 + 4 * t + (2 - 2 * t) + (2 - 2 * t) - 2 * (2 + 4 * t) = 2 - 8 * t by ring,
    show 2 + 4 * t + (2 - 2 * t) + (2 - 2 * t) - 2 * (2 - 2 * t) = 2 + 4 * t by ring,
    ← add_div, div_le_div_iff₀ hp hq] at h₄
  linarith

theorem cor_chamber :
    (∀ B : Matrix (Fin 3) (Fin 3) ℝ, B.PosSemidef →
      (∀ i j, |B i j - if i = j then 1 else 0| ≤ 1 / 10) → Chamber B) ∧
    (∀ t : ℝ, 1 / 10 < t → t < 1 / 2 → (chamberFamily t).PosSemidef ∧
      (∀ i j, |chamberFamily t i j - if i = j then 1 else 0| = t) ∧
      ¬ Chamber (chamberFamily t)) ∧
    ∀ r : ℝ, 1 / 10 < r → ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.PosSemidef ∧
      (∀ i j, |B i j - if i = j then 1 else 0| ≤ r) ∧ ¬ Chamber B := by
  refine ⟨fun B _ hε ↦ chamber_of_entry_le hε, fun t ht ht' ↦ ⟨chamberFamily_posSemidef
    (by linarith) ht', chamberFamily_entry (by linarith), not_chamber_chamberFamily ht⟩,
    fun r hr ↦ ?_⟩
  have h1 : 1 / 10 < min r (1 / 5) := lt_min hr (by norm_num)
  refine ⟨chamberFamily (min r (1 / 5)), chamberFamily_posSemidef (by linarith)
    ((min_le_right _ _).trans_lt (by norm_num)), fun i j ↦ ?_, not_chamber_chamberFamily h1⟩
  rw [chamberFamily_entry (by linarith)]
  exact min_le_left _ _

open Matrix in
theorem chamberFamily_posSemidef_le :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → (chamberFamily t).PosSemidef) ∧
    ∀ t : ℝ, 1 / 10 < t → t ≤ 1 / 2 → (chamberFamily t).PosSemidef ∧
      (∀ i j, |chamberFamily t i j - if i = j then 1 else 0| = t) ∧
      ¬ Chamber (chamberFamily t) := by
  have hpsd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → (chamberFamily t).PosSemidef := by
    intro t ht0 ht
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [chamberFamily]
    · have e : star x ⬝ᵥ (chamberFamily t *ᵥ x) =
          (1 + 2 * t) * (x 0 - x 1) ^ 2 / 2 + (x 0 + x 1 + 2 * t * x 2) ^ 2 / 2 +
            (1 - t - 2 * t ^ 2) * x 2 ^ 2 := by
        simp [chamberFamily, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        ring
      rw [e]
      have h1 : 0 ≤ 1 - t - 2 * t ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 ht) (by linarith : (0 : ℝ) ≤ 1 + t)]
      have h2 : 0 ≤ 1 + 2 * t := by linarith
      exact add_nonneg (add_nonneg (div_nonneg (mul_nonneg h2 (sq_nonneg _)) (by norm_num))
        (div_nonneg (sq_nonneg _) (by norm_num))) (mul_nonneg h1 (sq_nonneg _))
  exact ⟨hpsd, fun t ht ht' ↦ ⟨hpsd t (by linarith) ht', chamberFamily_entry (by linarith),
    not_chamber_chamberFamily ht⟩⟩

theorem chamber_cube_iff {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) :
    (∀ s₁ s₂ s₃ : ℝ, L ≤ s₁ → s₁ ≤ U → L ≤ s₂ → s₂ ≤ U → L ≤ s₃ → s₃ ≤ U →
      0 < s₁ + s₂ + s₃ - 2 * s₁ ∧ 0 < s₁ + s₂ + s₃ - 2 * s₂ ∧ 0 < s₁ + s₂ + s₃ - 2 * s₃ ∧
      1 / (s₁ + s₂ + s₃ - 2 * s₁) ≤ 1 / (s₁ + s₂ + s₃ - 2 * s₂) + 1 / (s₁ + s₂ + s₃ - 2 * s₃) ∧
      1 / (s₁ + s₂ + s₃ - 2 * s₂) ≤ 1 / (s₁ + s₂ + s₃ - 2 * s₃) + 1 / (s₁ + s₂ + s₃ - 2 * s₁) ∧
      1 / (s₁ + s₂ + s₃ - 2 * s₃) ≤ 1 / (s₁ + s₂ + s₃ - 2 * s₁) + 1 / (s₁ + s₂ + s₃ - 2 * s₂)) ↔
    3 * U ≤ 4 * L := by
  constructor
  · intro h
    obtain ⟨h1, -, -, h4, -, -⟩ := h U L L hLU le_rfl le_rfl hLU le_rfl hLU
    rw [show U + L + L - 2 * U = 2 * L - U by ring] at h1
    rw [show U + L + L - 2 * U = 2 * L - U by ring, show U + L + L - 2 * L = U by ring] at h4
    rw [show 1 / U + 1 / U = 2 / U by ring, div_le_div_iff₀ h1 (by linarith)] at h4
    linarith
  · intro h s₁ s₂ s₃ a₁ b₁ a₂ b₂ a₃ b₃
    rw [show s₁ + s₂ + s₃ - 2 * s₁ = s₂ + s₃ - s₁ by ring,
      show s₁ + s₂ + s₃ - 2 * s₂ = s₃ + s₁ - s₂ by ring,
      show s₁ + s₂ + s₃ - 2 * s₃ = s₁ + s₂ - s₃ by ring]
    have p₁ : 0 < s₂ + s₃ - s₁ := by linarith
    have p₂ : 0 < s₃ + s₁ - s₂ := by linarith
    have p₃ : 0 < s₁ + s₂ - s₃ := by linarith
    exact ⟨p₁, p₂, p₃,
      one_div_le_add_one_div (s := s₁) p₁ p₂ p₃ (by ring) (by linarith),
      one_div_le_add_one_div (s := s₂) p₂ p₃ p₁ (by ring) (by linarith),
      one_div_le_add_one_div (s := s₃) p₃ p₁ p₂ (by ring) (by linarith)⟩

end P0059
