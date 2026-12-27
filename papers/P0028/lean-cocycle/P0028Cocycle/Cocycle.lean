module

public import P0028Cocycle.Theorems
public import B0039.Main

@[expose] public section

namespace P0028Cocycle

open B0039 B0108 MeasureTheory

theorem eq_one_of_mem_finite {Λ : Type*} [Group Λ]
    (htf : ∀ (u : Λ) (n : ℕ), 0 < n → u ^ n = 1 → u = 1) {L : Subgroup Λ}
    (hL : (L : Set Λ).Finite) {u : Λ} (hu : u ∈ L) : u = 1 := by
  have : Finite L := hL.to_subtype
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨u, hu⟩ : L))
  refine htf u n hn ?_
  have h := congrArg L.subtype hpow
  simpa using h

theorem coboundary_of_mem_finite {Γ Λ Ω : Type*} [Group Γ] [Group Λ] [MeasurableSpace Ω]
    {μ : Measure Ω} [MulAction Γ Ω] (htf : ∀ (u : Λ) (n : ℕ), 0 < n → u ^ n = 1 → u = 1)
    {α : Γ → Ω → Λ} {t : Ω → Λ} {L : Subgroup Λ} (hL : (L : Set Λ).Finite)
    (hred : ∀ g, ∀ᵐ x ∂μ, (t (g • x))⁻¹ * α g x * t x ∈ L) :
    ∀ g, ∀ᵐ x ∂μ, α g x = t (g • x) * (t x)⁻¹ := by
  intro g
  filter_upwards [hred g] with x hx
  have h1 := eq_one_of_mem_finite htf hL hx
  rw [mul_assoc, inv_mul_eq_one] at h1
  exact eq_mul_inv_of_mul_eq h1.symm

theorem cor_reduction_sofic : NoHadamardExpanders →
    ∀ {Γ Λ Ω : Type} [Group Γ] [Group Λ] [Countable Λ] [MeasurableSpace Λ]
      [DiscreteMeasurableSpace Λ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
      HadamardFixedPointProperty Γ → IsSofic Λ →
      ∀ [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [MulAction Γ Ω]
        [MeasurableConstSMul Γ Ω] [ErgodicSMul Γ Ω μ] (α : Γ → Ω → Λ),
        (∀ g, Measurable (α g)) → (∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) →
        ∃ (t : Ω → Λ) (L : Subgroup Λ), Measurable t ∧ (L : Set Λ).Finite ∧
          ∀ g, ∀ᵐ x ∂μ, (t (g • x))⁻¹ * α g x * t x ∈ L := by
  intro hH Γ Λ Ω _ _ _ _ _ S hS hFP hΛ _ μ _ _ _ _ α hα hc
  obtain ⟨Y, hY, hsep, ρ, hρ⟩ := sofic_proper_action hH Λ hΛ
  obtain ⟨t, L, _, ht, hL, _, hred⟩ := B0108.R0251 S hS hFP Y ρ hρ μ α hα hc
  exact ⟨t, L, ht, hL, hred⟩

theorem cor_coboundary_of_proper :
    ∀ {Γ Λ Ω : Type} [Group Γ] [Group Λ] [Countable Λ] [MeasurableSpace Λ]
      [DiscreteMeasurableSpace Λ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
      HadamardFixedPointProperty Γ → (∀ (u : Λ) (n : ℕ), 0 < n → u ^ n = 1 → u = 1) →
      ∀ (Y : HadamardSpace) [Nonempty Y] [TopologicalSpace.SeparableSpace Y]
        (ρ : Λ →* (Y ≃ᵢ Y)), MetricallyProper ρ →
      ∀ [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [MulAction Γ Ω]
        [MeasurableConstSMul Γ Ω] [ErgodicSMul Γ Ω μ] (α : Γ → Ω → Λ),
        (∀ g, Measurable (α g)) → (∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) →
        ∃ t : Ω → Λ, Measurable t ∧ ∀ g, ∀ᵐ x ∂μ, α g x = t (g • x) * (t x)⁻¹ := by
  intro Γ Λ Ω _ _ _ _ _ S hS hFP htf Y _ _ ρ hρ _ μ _ _ _ _ α hα hc
  obtain ⟨t, L, _, ht, hL, _, hred⟩ := B0108.R0251 S hS hFP Y ρ hρ μ α hα hc
  exact ⟨t, ht, coboundary_of_mem_finite htf hL hred⟩

theorem cor_coboundary_sofic : NoHadamardExpanders →
    ∀ {Γ Λ Ω : Type} [Group Γ] [Group Λ] [Countable Λ] [MeasurableSpace Λ]
      [DiscreteMeasurableSpace Λ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
      HadamardFixedPointProperty Γ → IsSofic Λ →
      (∀ (u : Λ) (n : ℕ), 0 < n → u ^ n = 1 → u = 1) →
      ∀ [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [MulAction Γ Ω]
        [MeasurableConstSMul Γ Ω] [ErgodicSMul Γ Ω μ] (α : Γ → Ω → Λ),
        (∀ g, Measurable (α g)) → (∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) →
        ∃ t : Ω → Λ, Measurable t ∧ ∀ g, ∀ᵐ x ∂μ, α g x = t (g • x) * (t x)⁻¹ := by
  intro hH Γ Λ Ω _ _ _ _ _ S hS hFP hΛ htf _ μ _ _ _ _ α hα hc
  obtain ⟨t, L, ht, hL, hred⟩ := cor_reduction_sofic hH S hS hFP hΛ μ α hα hc
  exact ⟨t, ht, coboundary_of_mem_finite htf hL hred⟩

theorem cor_coboundary_entropy : NoHadamardExpanders →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Γ : Type) [Group Γ] (S : Finset Γ),
      Subgroup.closure (S : Set Γ) = ⊤ → HadamardFixedPointProperty Γ →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (Λ Ω : Type) [Group Λ] [Countable Λ] [MeasurableSpace Λ]
        [DiscreteMeasurableSpace Λ] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        [MulAction Γ Ω] [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ]
        (α : Γ → Ω → Λ), IsSofic Λ → (∀ (u : Λ) (n : ℕ), 0 < n → u ^ n = 1 → u = 1) →
        (∀ g, Measurable (α g)) →
        (∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) →
        ∀ HS : ℝ, 0 ≤ HS → (∑ s ∈ S, lawEntropy μ (α s)) ≤ ENNReal.ofReal (HS * S.card) →
        ErgodicSMul Γ Ω μ → ∃ t : Ω → Λ, Measurable t ∧
          lawEntropy μ t ≤ ENNReal.ofReal (K * (1 + 4 * A ^ 2 * (3 + Real.logb 2 S.card + HS))) ∧
          ∀ g, ∀ᵐ x ∂μ, α g x = t (g • x) * (t x)⁻¹ := by
  intro hH
  obtain ⟨K, hK, hB⟩ := B0108.R0252 hH
  refine ⟨K, hK, fun Γ _ S hS hFP => ?_⟩
  obtain ⟨A, hA, hAB⟩ := hB Γ S hS hFP
  refine ⟨A, hA, fun Λ Ω _ _ _ _ _ μ _ _ _ _ α hΛ htf hα hc HS hHS hbud herg => ?_⟩
  obtain ⟨t, L, ht, hL, hred, hent, -⟩ := (hAB Λ Ω μ α hΛ hα hc HS hHS hbud).2 herg
  exact ⟨t, ht, hent, coboundary_of_mem_finite htf hL hred⟩

theorem cor_finite_or_not_sofic : NoHadamardExpanders →
    ∀ (Γ : Type) [Group Γ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
      HadamardFixedPointProperty Γ → Finite Γ ∨ ¬ IsSofic Γ := by
  intro hH Γ _ S hS hFP
  have : Countable Γ := countable_of_closure_finset S hS
  exact finite_or_not_sofic hH Γ hFP

theorem cor_not_noHadamardExpanders :
    ∀ (Γ : Type) [Group Γ] [Infinite Γ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
      IsSofic Γ → HadamardFixedPointProperty Γ → ¬ NoHadamardExpanders := by
  intro Γ _ _ S hS hΓ hFP hH
  rcases cor_finite_or_not_sofic hH Γ S hS hFP with h | h
  · exact not_finite Γ
  · exact h hΓ

end P0028Cocycle
