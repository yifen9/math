module

public import P0060.Basic

public section

namespace P0060

open B0174 B0174.Statements

theorem sl3SpectralGap_sharp :
    ∀ (p : ℕ) [Fact p.Prime] (𝒦 : Type) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
      (ρ : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) →* (𝒦 →ₗᵢ[ℂ] 𝒦)) (v : 𝒦),
      (∀ u : 𝒦, (∀ g, ρ g u = u) → inner ℂ u v = 0) →
        ‖v‖ ≤ 38404 * max ‖ρ (elemA p) v - v‖ ‖ρ (cycB p) v - v‖ := by
  intro p _ 𝒦 _ _ ρ v hv
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set β := max ‖ρ (elemA p) v - v‖ ‖ρ (cycB p) v - v‖ with hβ
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (le_max_left _ _)
  set ε := 12 * β with hε
  have hε0 : 0 ≤ ε := by positivity
  set γ := 2 * Real.sqrt (16 * ε * ‖v‖ + 5 * ε ^ 2) with hγ
  have hel := norm_rep_elementarySL_le ρ v ε (norm_rep_elementarySL_one_le ρ v)
  obtain ⟨g, hg⟩ := exists_two_mul_norm_sq_le ρ v hv
  have hgb := norm_rep_sub_le_of_isElementaryProduct ρ v γ hel 10 g (isElementaryProduct_ten g)
  have hγ2 : γ ^ 2 = 4 * (16 * ε * ‖v‖ + 5 * ε ^ 2) := by
    rw [hγ, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsq : ‖ρ g v - v‖ ^ 2 ≤ (10 * γ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by exact_mod_cast hgb) 2
  have hmain : 2 * ‖v‖ ^ 2 ≤ 400 * (16 * ε * ‖v‖ + 5 * ε ^ 2) := by
    nlinarith [hg, hsq, hγ2]
  have hv0 := norm_nonneg v
  by_contra hcon
  push Not at hcon
  have hlt : 38404 / 12 * ε < ‖v‖ := by
    rw [hε]
    linarith
  have hd : 1 / 3 * ε < ‖v‖ - 3200 * ε := by linarith
  have e1 : 1 / 3 * ε * (38404 / 12 * ε) ≤ (‖v‖ - 3200 * ε) * ‖v‖ :=
    mul_le_mul hd.le hlt.le (by linarith) (by linarith)
  have hpos : 0 < ‖v‖ := by linarith
  nlinarith [mul_pos (sub_pos.mpr hlt) hpos, mul_pos hpos hpos, mul_nonneg hε0 hε0,
    mul_nonneg hε0 hv0]

end P0060
