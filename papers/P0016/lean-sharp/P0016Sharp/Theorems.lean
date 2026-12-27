module

public import B0129.Verify

@[expose] public section

namespace P0016Sharp

open B0070 B0129 MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff

theorem thm_near_one : B0129.Statements.BorellDeficitNearOne := B0129.R0313

theorem thm_sharp : B0129.Statements.QuadraticPerturbationLimits := B0129.R0314

theorem thm_upper_constant : B0129.Statements.DeficitUpperConstantSharp := B0129.R0315

theorem thm_lower_factor : B0129.Statements.DeficitLowerFactorBound := B0129.R0316

theorem thm_angle_multiple : B0129.Statements.AngleMultipleDeficitComparison := B0129.R0317

local notation "𝔢₁" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

local notation "𝔢₂" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

local notation "𝔢₃" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

theorem cor_comparison_constant_lower {C : ℝ}
    (hC : ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
      (b r ρ : ℝ), MeasurableSet A → ‖u‖ = 1 → (γ[n]).real (halfSpace u b) = (γ[n]).real A →
      0 ≤ r → r ≤ ρ → ρ < 1 →
      √(1 - ρ) * (noiseStability r (halfSpace u b) - noiseStability r A) ≤
        C * √(1 - r) * (noiseStability ρ (halfSpace u b) - noiseStability ρ A)) :
    1 + (2 ^ 12)⁻¹ ≤ C := by
  have h : B0129.Statements.BorellDeficitNearOne := B0129.R0313
  unfold B0129.Statements.BorellDeficitNearOne at h
  dsimp only at h
  obtain ⟨-, -, -, hd⟩ := h
  have hu : ‖𝔢₁‖ = 1 := by simp
  refine hd C fun B r ρ hB hB2 hr hrρ hρ ↦ ?_
  have hH : (γ[1]).real (halfSpace 𝔢₁ 0) = (γ[1]).real B := by
    rw [stdGaussian_real_halfSpace hu, normalCdf_zero, hB2]
    norm_num
  exact hC 1 B 𝔢₁ 0 r ρ hB hu hH hr hrρ hρ

theorem cor_eta_factor_le {b ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : ∀ (A : Set (EuclideanSpace ℝ (Fin 2))) (τ : ℝ), MeasurableSet A →
      (γ[2]).real A = (γ[2]).real (halfSpace 𝔢₂ b) → 0 ≤ τ → ∫ x in A, x ∂γ[2] = τ • 𝔢₂ →
      c * ∫ x, ((halfSpace 𝔢₂ b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace 𝔢₂ b).indicator 1) x ∂γ[2] ≤
        noiseStability ρ (halfSpace 𝔢₂ b) - noiseStability ρ A) :
    c ≤ 2 * (1 - ρ) := by
  by_contra hlt
  rw [not_le] at hlt
  have h : B0129.Statements.QuadraticPerturbationLimits := B0129.R0314
  unfold B0129.Statements.QuadraticPerturbationLimits at h
  dsimp only at h
  obtain ⟨-, -, h3⟩ := h
  obtain ⟨B, ⟨hB, hBm, τ, hτ, hBz⟩, -, hΔ⟩ := (h3 b ρ hρ0 hρ1).1 c hlt
  have := hc B τ hB hBm hτ hBz
  linarith

theorem cor_sq_factor_le {b ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : ∀ (A : Set (EuclideanSpace ℝ (Fin 2))) (τ : ℝ), MeasurableSet A →
      (γ[2]).real A = (γ[2]).real (halfSpace 𝔢₂ b) → 0 ≤ τ → ∫ x in A, x ∂γ[2] = τ • 𝔢₂ →
      c * (γ[2]).real (A ∆ halfSpace 𝔢₂ b) ^ 2 ≤
        noiseStability ρ (halfSpace 𝔢₂ b) - noiseStability ρ A) :
    c ≤ exp 1 * π / 4 * ρ * √(1 - ρ) * exp (ρ * b ^ 2 / (1 + ρ)) / √(1 + ρ) := by
  by_contra hlt
  rw [not_le] at hlt
  have h : B0129.Statements.QuadraticPerturbationLimits := B0129.R0314
  unfold B0129.Statements.QuadraticPerturbationLimits at h
  dsimp only at h
  obtain ⟨-, -, h3⟩ := h
  obtain ⟨B, ⟨hB, hBm, τ, hτ, hBz⟩, -, hΔ⟩ := (h3 b ρ hρ0 hρ1).2.1 c hlt
  have := hc B τ hB hBm hτ hBz
  linarith

theorem cor_no_exponent_below_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {c θ : ℝ} (hc : 0 < c)
    (hθ : θ < 1) :
    ∃ (ρ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)) (b t : ℝ),
      0 < ρ ∧ ρ < 1 ∧ MeasurableSet A ∧ (γ[2]).real A = a ∧ ‖u‖ = 1 ∧ 0 ≤ t ∧
      ∫ x in A, x ∂γ[2] = t • u ∧ (γ[2]).real (halfSpace u b) = (γ[2]).real A ∧
      0 < ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[2] ∧
      noiseStability ρ (halfSpace u b) - noiseStability ρ A <
        c * (1 - ρ) ^ θ * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[2] := by
  have h : B0129.Statements.QuadraticPerturbationLimits := B0129.R0314
  unfold B0129.Statements.QuadraticPerturbationLimits at h
  dsimp only at h
  obtain ⟨-, -, h3⟩ := h
  have hu : ‖𝔢₂‖ = 1 := by simp
  have hHa : (γ[2]).real (halfSpace 𝔢₂ (normalQuantile (1 - a))) = a := by
    rw [stdGaussian_real_halfSpace hu, normalCdf_normalQuantile ⟨by linarith, by linarith⟩]
    ring
  have hθ1 : 0 < 1 - θ := by linarith
  have hc4 : 0 < c / 4 := by positivity
  set w := min (1 / 2) ((c / 4) ^ (1 - θ)⁻¹)
  have hw0 : 0 < w := lt_min (by norm_num) (Real.rpow_pos_of_pos hc4 _)
  have hw1 : w ≤ 1 / 2 := min_le_left _ _
  have hwc : w ^ (1 - θ) ≤ c / 4 := by
    calc w ^ (1 - θ) ≤ ((c / 4) ^ (1 - θ)⁻¹) ^ (1 - θ) :=
          Real.rpow_le_rpow hw0.le (min_le_right _ _) hθ1.le
      _ = c / 4 := Real.rpow_inv_rpow hc4.le hθ1.ne'
  have hwθ : 0 < w ^ θ := Real.rpow_pos_of_pos hw0 θ
  have h4 : w ≤ c / 4 * w ^ θ := by
    calc w = w ^ θ * w ^ (1 - θ) := by
          rw [← Real.rpow_add hw0, show θ + (1 - θ) = (1 : ℝ) by ring, Real.rpow_one]
      _ ≤ w ^ θ * (c / 4) := mul_le_mul_of_nonneg_left hwc hwθ.le
      _ = c / 4 * w ^ θ := mul_comm _ _
  have hκ : 2 * (1 - (1 - w)) < c * (1 - (1 - w)) ^ θ := by
    rw [show 1 - (1 - w) = w by ring]
    nlinarith [mul_pos hc hwθ]
  obtain ⟨B, ⟨hB, hBm, τ, hτ, hBz⟩, hη, hΔ⟩ :=
    (h3 (normalQuantile (1 - a)) (1 - w) (by linarith) (by linarith)).1 _ hκ
  exact ⟨1 - w, B, 𝔢₂, normalQuantile (1 - a), τ, by linarith, by linarith, hB, hBm.trans hHa,
    hu, hτ, hBz, hBm.symm, hη, hΔ⟩

theorem cor_upper_constant_ge_two {b ρ C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hC : ∀ (A : Set (EuclideanSpace ℝ (Fin 1))) (τ : ℝ), MeasurableSet A →
      (γ[1]).real A = (γ[1]).real (halfSpace 𝔢₁ b) → 0 ≤ τ → ∫ x in A, x ∂γ[1] = τ • 𝔢₁ →
      noiseStability ρ (halfSpace 𝔢₁ b) - noiseStability ρ A ≤
        C * ∫ x, ((halfSpace 𝔢₁ b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace 𝔢₁ b).indicator 1) x ∂γ[1]) :
    2 ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have h : B0129.Statements.DeficitUpperConstantSharp := B0129.R0315
  unfold B0129.Statements.DeficitUpperConstantSharp at h
  dsimp only at h
  obtain ⟨A, hA, hAm, ⟨τ, hτ, hAz⟩, -, hΔ⟩ := h b ρ C hρ0 hρ1 hlt
  have := hC A τ hA hAm hτ hAz
  linarith

theorem cor_lower_factor_le {ρ b c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb8 : 8 ≤ |b|)
    (hbρ : 2 / √(1 - ρ ^ 2) ≤ |b|)
    (hc : ∀ (A : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      MeasurableSet A → ‖u‖ = 1 → 0 ≤ t → ∫ x in A, x ∂γ[2] = t • u →
      (γ[2]).real (halfSpace u b) = (γ[2]).real A →
      c * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[2] ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A) :
    c ≤ 2 ^ 12 / (ρ * (1 + |b|)) := by
  have h : B0129.Statements.DeficitLowerFactorBound := B0129.R0316
  unfold B0129.Statements.DeficitLowerFactorBound at h
  dsimp only at h
  obtain ⟨A, u, hA, hu, ⟨t, ht, hAz⟩, hm, hη, hΔ⟩ := h ρ b hρ0 hρ1 hb8 hbρ
  have h1 := hc A u t hA hu ht hAz hm
  have hpos : 0 < ρ * (1 + |b|) := by positivity
  rw [le_div_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]

theorem cor_angle_multiple_unrestricted :
    ¬ ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) (b ρ : ℝ)
      (j : ℕ), MeasurableSet A → ‖u‖ = 1 → (γ[n]).real A = 1 / 2 →
      (γ[n]).real (halfSpace u b) = 1 / 2 → -1 ≤ ρ → ρ ≤ 1 → 0 < j →
      noiseStability (cos (j * arccos ρ)) (halfSpace u b) -
          noiseStability (cos (j * arccos ρ)) A ≤
        j * (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
  intro hall
  have h : B0129.Statements.AngleMultipleDeficitComparison := B0129.R0317
  unfold B0129.Statements.AngleMultipleDeficitComparison at h
  dsimp only at h
  obtain ⟨-, h2, h3, -⟩ := h
  obtain ⟨hA, hAm, -⟩ := h2 3 (by norm_num)
  have hu : ‖𝔢₃‖ = 1 := by simp
  have hH : (γ[3]).real (halfSpace 𝔢₃ 0) = 1 / 2 := by
    rw [stdGaussian_real_halfSpace hu, normalCdf_zero]
    norm_num
  obtain ⟨e1, e4⟩ := h3 𝔢₃ 0 hu hH
  have hg : arccos (cos (15 * π / 32)) = 15 * π / 32 :=
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have key := hall 3 _ 𝔢₃ 0 (cos (15 * π / 32)) 4 hA hu hAm hH (Real.neg_one_le_cos _)
    (Real.cos_le_one _) (by norm_num)
  rw [hg, Nat.cast_ofNat, e1, e4] at key
  norm_num at key

theorem cor_near_one_set_eq (t : ℝ) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)} =
      (halfSpace 𝔢₁ 0 \ halfSpace 𝔢₁ t) ∪ halfSpace (-𝔢₁) t := by
  ext x
  have h1 : ⟪𝔢₁, x⟫ = x 0 := inner_single_one 0 x
  have h2 : ⟪-𝔢₁, x⟫ = -x 0 := by rw [inner_neg_left, h1]
  show (x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)) ↔ ((0 ≤ ⟪𝔢₁, x⟫ ∧ ¬ t ≤ ⟪𝔢₁, x⟫) ∨ t ≤ ⟪-𝔢₁, x⟫)
  rw [h1, h2]
  constructor
  · rintro (h | ⟨h3, h4⟩)
    · exact Or.inr (by linarith)
    · exact Or.inl ⟨h3, not_le.mpr h4⟩
  · rintro (⟨h3, h4⟩ | h)
    · exact Or.inr ⟨h3, not_le.mp h4⟩
    · exact Or.inl (by linarith)

theorem cor_sq_factor_measure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {ρ κ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1)
    (hκ : exp 1 * π / 4 * ρ * √(1 - ρ) * exp (ρ * normalQuantile (1 - a) ^ 2 / (1 + ρ)) /
      √(1 + ρ) < κ) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      MeasurableSet A ∧ (γ[2]).real A = a ∧ ‖u‖ = 1 ∧ 0 ≤ t ∧ ∫ x in A, x ∂γ[2] = t • u ∧
      (γ[2]).real (halfSpace u (normalQuantile (1 - a))) = (γ[2]).real A ∧
      0 < (γ[2]).real (A ∆ halfSpace u (normalQuantile (1 - a))) ∧
      noiseStability ρ (halfSpace u (normalQuantile (1 - a))) - noiseStability ρ A <
        κ * (γ[2]).real (A ∆ halfSpace u (normalQuantile (1 - a))) ^ 2 := by
  have h : B0129.Statements.QuadraticPerturbationLimits := B0129.R0314
  unfold B0129.Statements.QuadraticPerturbationLimits at h
  dsimp only at h
  obtain ⟨-, -, h3⟩ := h
  have hu : ‖𝔢₂‖ = 1 := by simp
  have hHa : (γ[2]).real (halfSpace 𝔢₂ (normalQuantile (1 - a))) = a := by
    rw [stdGaussian_real_halfSpace hu, normalCdf_normalQuantile ⟨by linarith, by linarith⟩]
    ring
  obtain ⟨B, ⟨hB, hBm, τ, hτ, hBz⟩, hd, hΔ⟩ := (h3 (normalQuantile (1 - a)) ρ hρ0 hρ1).2.1 κ hκ
  exact ⟨B, 𝔢₂, τ, hB, hBm.trans hHa, hu, hτ, hBz, hBm.symm, hd, hΔ⟩

theorem cor_sharp_constant_bounds {b ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    exp 1 * π / 4 * ρ * √(1 - ρ) / √2 ≤
        exp 1 * π / 4 * ρ * √(1 - ρ) * exp (ρ * b ^ 2 / (1 + ρ)) / √(1 + ρ) ∧
      exp 1 * π / 4 * ρ * √(1 - ρ) * exp (ρ * b ^ 2 / (1 + ρ)) / √(1 + ρ) ≤
        exp 1 * π / 4 * exp (b ^ 2 / 2) * ρ * √(1 - ρ) := by
  have hs : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  have hK : 0 < exp 1 * π / 4 * ρ * √(1 - ρ) := by positivity
  have hE1 : 1 ≤ exp (ρ * b ^ 2 / (1 + ρ)) := Real.one_le_exp (by positivity)
  have hE2 : exp (ρ * b ^ 2 / (1 + ρ)) ≤ exp (b ^ 2 / 2) := by
    apply Real.exp_le_exp.2
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [sq_nonneg b]
  have hs1 : 1 ≤ √(1 + ρ) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + ρ) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : √(1 + ρ) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < √(1 + ρ) := lt_of_lt_of_le one_pos hs1
  have h2 : 0 < √(2 : ℝ) := by positivity
  constructor
  · rw [div_le_div_iff₀ h2 hs0]
    have i1 := mul_le_mul_of_nonneg_left hs2 hK.le
    have i2 := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hK.le h2.le)
    nlinarith
  · rw [div_le_iff₀ hs0]
    have i1 := mul_le_mul_of_nonneg_left hE2 hK.le
    have i2 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hK.le (exp_pos (b ^ 2 / 2)).le)
    nlinarith

theorem cor_angle_multiple_small_k {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} {b g : ℝ} {k : ℕ} (hA : MeasurableSet A) (hu : ‖u‖ = 1)
    (hA2 : (γ[n]).real A = 1 / 2) (hH : (γ[n]).real (halfSpace u b) = 1 / 2) (hk : k ≤ 3)
    (hg0 : 0 ≤ g) (hg1 : g ≤ π / 2) :
    noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A ≤
      k * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A) := by
  have h : B0129.Statements.AngleMultipleDeficitComparison := B0129.R0317
  unfold B0129.Statements.AngleMultipleDeficitComparison at h
  dsimp only at h
  obtain ⟨h1, -⟩ := h
  refine h1 n A u b g k hA hu hA2 hH ?_
  by_cases hkg : (k : ℝ) * g ≤ π
  · exact Or.inl ⟨hg0, hkg⟩
  · right
    have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have h3 := mul_le_mul_of_nonneg_right hk' hg0
    refine ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hg1, ?_⟩
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)

end P0016Sharp
