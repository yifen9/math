module

public import P0042.Theorems

public section

namespace P0042

open B0124 MeasureTheory ProbabilityTheory Real Set Filter Topology
open B0070 (noiseStability halfSpace halfSpaceNoiseStability)
open scoped RealInnerProductSpace

theorem noiseStability_halfSpace_eq {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (b : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    noiseStability ρ (halfSpace u b) = halfSpaceNoiseStability ρ (gaussianTail b) := by
  rw [noiseStability_halfSpace_of_mem_Ioo hu b hρ, B0070.stdGaussian_real_halfSpace hu,
    ← gaussianTail_eq_one_sub_normalCdf]

theorem cor_band_halfSpaceValue : ∀ ρ : ℝ, -1 < ρ → ρ < 0 → ∀ C ε : ℝ, 0 < ε →
    ∃ L p₀ : ℝ, 0 < p₀ ∧
    ∀ (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ), MeasurableSet A →
      let p := (stdGaussian (EuclideanSpace ℝ (Fin d))).real A
      0 < p → p ≤ p₀ → gaussianTail b = p →
      noiseStability ρ A ≤ C * halfSpaceNoiseStability ρ p →
      ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ normalBand u b L) ≤ ε * p := by
  intro ρ hρ1 hρ0 C ε hε
  obtain ⟨L, p₀, hp₀, h⟩ := thm_band ρ hρ1 hρ0 C ε hε
  refine ⟨L, p₀, hp₀, fun d A b hA hp hpp hb hS ↦ h d A b hA hp hpp hb fun w hw ↦ ?_⟩
  rw [noiseStability_halfSpace_eq hw b ⟨hρ1, by linarith⟩, hb]
  exact hS

theorem cor_band_one_direction : ∀ ρ : ℝ, -1 < ρ → ρ < 0 → ∀ C ε : ℝ, 0 < ε →
    ∃ L p₀ : ℝ, 0 < p₀ ∧
    ∀ (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ) (w : EuclideanSpace ℝ (Fin d)),
      MeasurableSet A → ‖w‖ = 1 →
      let p := (stdGaussian (EuclideanSpace ℝ (Fin d))).real A
      0 < p → p ≤ p₀ → gaussianTail b = p →
      noiseStability ρ A ≤ C * noiseStability ρ (halfSpace w b) →
      ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A \ normalBand u b L) ≤ ε * p := by
  intro ρ hρ1 hρ0 C ε hε
  obtain ⟨L, p₀, hp₀, h⟩ := cor_band_halfSpaceValue ρ hρ1 hρ0 C ε hε
  refine ⟨L, p₀, hp₀, fun d A b w hA hw hp hpp hb hS ↦ h d A b hA hp hpp hb ?_⟩
  rw [noiseStability_halfSpace_eq hw b ⟨hρ1, by linarith⟩, hb] at hS
  exact hS

theorem cor_halfSpace_order {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) :
    ∃ c : ℝ, 0 < c ∧
      (∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) (b : ℝ), ‖u‖ = 1 → 1 ≤ b →
        c * gaussianTail b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) ≤ noiseStability ρ (halfSpace u b) ∧
        noiseStability ρ (halfSpace u b) ≤ 2 * gaussianTail b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2)) ∧
      ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (b : ℝ), MeasurableSet A →
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A = gaussianTail b → 1 ≤ b →
        c * gaussianTail b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) ≤ noiseStability ρ A := by
  obtain ⟨c, hc, h⟩ := exists_mul_sq_mul_exp_le_halfSpaceNoiseStability hρ1 hρ0
  refine ⟨c, hc, fun n u b hu hb ↦ ⟨?_, noiseStability_halfSpace_le hρ1 hρ0 hu hb⟩,
    fun n A b hA hAb hb ↦ (h b hb).trans ?_⟩
  · rw [noiseStability_halfSpace_eq hu b ⟨hρ1, by linarith⟩]
    exact h b hb
  · have hS := halfSpaceNoiseStability_le_noiseStability hA ⟨hρ1, hρ0.le⟩
    rwa [hAb] at hS

theorem cor_halfSpace_formula {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ)
    {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    noiseStability ρ (halfSpace u b) = gaussianTail b ^ 2 +
      ∫ a in (0 : ℝ)..ρ, exp (-b ^ 2 / (1 + a)) / (2 * π * √(1 - a ^ 2)) := by
  have hρ : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ1, hρ2⟩
  rw [noiseStability_halfSpace_eq_upperOrthantProbability hu b hρ, upperOrthantProbability_eq hρ,
    ← gaussianTail_eq_one_sub_normalCdf]
  congr 1
  · ring
  · refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [bivariateNormalPDF_self a b (B0070.uIcc_subset_Ioo hρ ha), B0070.bivariateNormalDensity]

theorem cor_max_projections {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ b : ℝ, gaussianTail b = 1 / k →
      ∀ (d : ℕ) (u : Fin k → EuclideanSpace ℝ (Fin d)), (∀ i, ‖u i‖ = 1) →
        exp (-1) - ε ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ ≤ b} := by
  obtain ⟨T, hT⟩ := exists_le_measureReal_forall_inner_le hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / gaussianTail T)
  refine ⟨k₀, fun k hk b hb d u hu ↦ ?_⟩
  have hT0 := gaussianTail_pos T
  have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀pos : (0 : ℝ) < k₀ := lt_trans (one_div_pos.2 hT0) hk₀
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le hk₀pos hk'
  have hbT : T ≤ b := by
    refine le_of_gaussianTail_le ?_
    have h1 : 1 / gaussianTail T < k := lt_of_lt_of_le hk₀ hk'
    rw [div_lt_iff₀ hT0] at h1
    rw [hb, div_le_iff₀ hkpos]
    linarith
  have h := hT d k u (fun _ ↦ b) hu (fun _ ↦ hbT)
  have hs : ∑ _i : Fin k, gaussianTail b = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb]
    exact mul_one_div_cancel hkpos.ne'
  simp only [hs] at h
  exact h

end P0042
