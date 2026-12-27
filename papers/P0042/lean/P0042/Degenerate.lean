module

public import P0042.HalfSpace

public section

namespace P0042

open B0124 MeasureTheory ProbabilityTheory Real Set
open B0070 (noiseStability halfSpace halfSpaceNoiseStability)

theorem cor_band_empty_of_lt_one {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {C : ℝ} (hC : C < 1)
    {d : ℕ} (hd : 1 ≤ d) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {b : ℝ}
    (hb : 1 ≤ b) (hAb : gaussianTail b = (stdGaussian (EuclideanSpace ℝ (Fin d))).real A) :
    ¬ ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
      noiseStability ρ A ≤ C * noiseStability ρ (halfSpace w b) := by
  intro h
  obtain ⟨c, hc, hlow⟩ := exists_mul_sq_mul_exp_le_halfSpaceNoiseStability hρ1 hρ0
  have hw : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by
    simp
  have hH := noiseStability_halfSpace_eq hw b ⟨hρ1, by linarith⟩
  have hpos : 0 < halfSpaceNoiseStability ρ (gaussianTail b) :=
    lt_of_lt_of_le (mul_pos (mul_pos hc (pow_pos (gaussianTail_pos b) 2)) (exp_pos _))
      (hlow b hb)
  have hBor := halfSpaceNoiseStability_le_noiseStability hA ⟨hρ1, hρ0.le⟩
  rw [← hAb] at hBor
  have h1 := h _ hw
  rw [hH] at h1
  nlinarith [mul_pos (sub_pos.2 hC) hpos]

theorem cor_band_of_one_le {ε : ℝ} (hε : 1 ≤ ε) {d : ℕ} (hd : 1 ≤ d)
    (A : Set (EuclideanSpace ℝ (Fin d))) (b L : ℝ) :
    (∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ normalBand u b L) ≤
        ε * (stdGaussian (EuclideanSpace ℝ (Fin d))).real A) ∧
    ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ normalBand u b L) ≤
        ε * (stdGaussian (EuclideanSpace ℝ (Fin d))).real A := by
  have key : ∀ u : EuclideanSpace ℝ (Fin d),
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ normalBand u b L) ≤
        ε * (stdGaussian (EuclideanSpace ℝ (Fin d))).real A :=
    fun u ↦ (measureReal_mono sdiff_subset).trans (le_mul_of_one_le_left measureReal_nonneg hε)
  have hw : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by
    simp
  exact ⟨⟨_, hw, key _⟩, fun u _ ↦ key u⟩

theorem cor_simplex_lower_of_one_le {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {ε : ℝ} (hε : 1 ≤ ε)
    {k d : ℕ} (hk : 2 ≤ k) (A : Fin k → Set (EuclideanSpace ℝ (Fin d))) (hA : IsPartition A) :
    (1 - ε) * simplexConstant ρ k ≤ 0 ∧
      (1 - ε) * simplexConstant ρ k ≤ ∑ i, noiseStability ρ (A i) := by
  have hc := simplexConstant_pos hρ1 (by linarith) hk
  have h0 : (1 - ε) * simplexConstant ρ k ≤ 0 := by nlinarith
  exact ⟨h0, h0.trans (Finset.sum_nonneg fun i _ ↦
    noiseStability_nonneg_of_measurableSet (hA.1 i))⟩

end P0042
