module

public import B0130.Verify
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace P0016Barycentre

open B0070 B0130 MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff

local notation "e₀" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem symmDiff_Icc_union_Iic_tail {t : ℝ} (ht : 0 < t) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ∆
        ((halfSpace e₀ 0 \ halfSpace e₀ t) ∪ halfSpace (-e₀) t) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 = t} := by
  ext x
  have hX : x ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ↔
      (0 ≤ x 0 ∧ x 0 ≤ t) ∨ x 0 ≤ -t := Iff.rfl
  have hY : x ∈ (halfSpace e₀ 0 \ halfSpace e₀ t) ∪ halfSpace (-e₀) t ↔
      (0 ≤ x 0 ∧ x 0 < t) ∨ x 0 ≤ -t := by
    have h1 : ⟪e₀, x⟫ = x 0 := inner_single_zero x
    have h2 : ⟪-e₀, x⟫ = -x 0 := by rw [inner_neg_left, h1]
    change (0 ≤ ⟪e₀, x⟫ ∧ ¬ t ≤ ⟪e₀, x⟫) ∨ t ≤ ⟪-e₀, x⟫ ↔ _
    rw [h1, h2, not_le]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  show _ ↔ x 0 = t
  rw [Set.mem_symmDiff, hX, hY]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h1 with h1 | h1
      · rcases h1.2.lt_or_eq with h3 | h3
        · exact absurd (Or.inl ⟨h1.1, h3⟩) h2
        · exact h3
      · exact absurd (Or.inr h1) h2
    · rcases h1 with h1 | h1
      · exact absurd (Or.inl ⟨h1.1, h1.2.le⟩) h2
      · exact absurd (Or.inr h1) h2
  · intro h
    refine Or.inl ⟨Or.inl ⟨by linarith, h.le⟩, ?_⟩
    rintro (h3 | h3)
    · linarith [h3.2]
    · linarith

theorem stdGaussian_coord_eq_zero (c : ℝ) :
    (γ[1]) {x : EuclideanSpace ℝ (Fin 1) | x 0 = c} = 0 := by
  have h := stdGaussian_inner_eq (E := EuclideanSpace ℝ (Fin 1)) norm_single_zero c
  simpa only [inner_single_zero] using h

theorem stdGaussian_symmDiff_Icc_union_Iic_tail {t : ℝ} (ht : 0 < t) :
    (γ[1]) ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ∆
        ((halfSpace e₀ 0 \ halfSpace e₀ t) ∪ halfSpace (-e₀) t)) = 0 := by
  rw [symmDiff_Icc_union_Iic_tail ht]
  exact stdGaussian_coord_eq_zero t

theorem noiseStability_Icc_union_Iic_tail {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    noiseStability σ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} =
      noiseStability σ ((halfSpace e₀ 0 \ halfSpace e₀ t) ∪ halfSpace (-e₀) t) := by
  have hXY := symmDiff_Icc_union_Iic_tail ht
  set X := {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}
  set Y := (halfSpace e₀ 0 \ halfSpace e₀ t) ∪ halfSpace (-e₀) t
  by_cases hσ : σ ∈ Ioo (-1 : ℝ) 1
  · exact noiseStability_congr_ae (measure_symmDiff_eq_zero_iff.1
      (stdGaussian_symmDiff_Icc_union_Iic_tail ht)) hσ
  have hσ2 : 1 ≤ σ ^ 2 := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hσ
    rcases hσ with h | h <;> nlinarith
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ2
  have hs : √(1 - σ ^ 2) = 0 := Real.sqrt_eq_zero'.2 (by linarith)
  have hOU : ∀ (B : Set (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)),
      ornsteinUhlenbeck σ (B.indicator 1) x = B.indicator 1 (σ • x) := by
    intro B x
    simp [ornsteinUhlenbeck, hs]
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≠ t → (x ∈ X ↔ x ∈ Y) := by
    intro x hx
    have h : x ∉ X ∆ Y := by
      rw [hXY]
      exact hx
    rw [Set.mem_symmDiff] at h
    constructor
    · intro hxX
      by_contra hxY
      exact h (Or.inl ⟨hxX, hxY⟩)
    · intro hxY
      by_contra hxX
      exact h (Or.inr ⟨hxY, hxX⟩)
  have h1 : ∀ᵐ x ∂γ[1], x 0 ≠ t := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using stdGaussian_coord_eq_zero t
  have h2 : ∀ᵐ x ∂γ[1], x 0 ≠ t / σ := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using stdGaussian_coord_eq_zero (t / σ)
  unfold noiseStability
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x hx1 hx2
  have hx3 : (σ • x) 0 ≠ t := by
    have e : (σ • x) 0 = σ * x 0 := by simp
    rw [e]
    intro h
    apply hx2
    rw [eq_div_iff hσ0]
    linarith
  have hind : ∀ z : EuclideanSpace ℝ (Fin 1), (z ∈ X ↔ z ∈ Y) →
      X.indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) z = Y.indicator 1 z := by
    intro z hz
    by_cases hzX : z ∈ X
    · rw [Set.indicator_of_mem hzX, Set.indicator_of_mem (hz.1 hzX)]
    · rw [Set.indicator_of_notMem hzX, Set.indicator_of_notMem (fun h ↦ hzX (hz.2 h))]
  rw [hOU, hOU, hind x (hmem x hx1), hind (σ • x) (hmem (σ • x) hx3)]

theorem cor_tail_sets_identify {t : ℝ} (ht : 0 < t) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ∆
        ((halfSpace e₀ 0 \ halfSpace e₀ t) ∪ halfSpace (-e₀) t) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 = t} ∧
    (γ[1]) ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ∆
        ((halfSpace e₀ 0 \ halfSpace e₀ t) ∪ halfSpace (-e₀) t)) = 0 ∧
    ∀ σ : ℝ, noiseStability σ (halfSpace e₀ 0) -
        noiseStability σ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} =
      noiseStability σ (halfSpace e₀ 0) -
        noiseStability σ ((halfSpace e₀ 0 \ halfSpace e₀ t) ∪ halfSpace (-e₀) t) :=
  ⟨symmDiff_Icc_union_Iic_tail ht, stdGaussian_symmDiff_Icc_union_Iic_tail ht,
    fun σ ↦ by rw [noiseStability_Icc_union_Iic_tail ht σ]⟩

variable {n : ℕ}

theorem cor_deficit_cos_le_cot {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {g : ℝ} (hg0 : 0 < g) (hg : g ≤ π / 2)
    {k : ℕ} (hk0 : 0 ≤ cos (k * g)) (hkg : cos (k * g) ≤ cos g) (hg1 : cos g < 1) :
    noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A ≤
      cot (g / 2) * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A) := by
  have h := noiseStability_deficit_le_sqrt hA hu hb hk0 hkg hg1
  have hΔ : 0 ≤ noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A :=
    sub_nonneg.2 (borell_noise_stability hA hu hb ⟨hk0.trans hkg, hg1⟩)
  have hs : 0 < sin (g / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 < cos (g / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hρs : 1 - cos g = 2 * sin (g / 2) ^ 2 := by
    have e := cos_two_mul_eq_one_sub (g / 2)
    rw [show 2 * (g / 2) = g by ring] at e
    rw [e]
    ring
  have hρc : 1 + cos g = 2 * cos (g / 2) ^ 2 := by
    have e := cos_two_mul (g / 2)
    rw [show 2 * (g / 2) = g by ring] at e
    rw [e]
    ring
  have e1 : √(1 - cos g) = √2 * sin (g / 2) := by
    rw [hρs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hs.le]
  have e2 : √(1 + cos g - 2 * cos (k * g)) ≤ √2 * cos (g / 2) :=
    calc √(1 + cos g - 2 * cos (k * g)) ≤ √(1 + cos g) := Real.sqrt_le_sqrt (by linarith)
      _ = √2 * cos (g / 2) := by
        rw [hρc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hc.le]
  have h2 : √2 * sin (g / 2) *
        (noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A) ≤
      √2 * cos (g / 2) * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A) := by
    rw [← e1]
    exact h.trans (mul_le_mul_of_nonneg_right e2 hΔ)
  have h3 : sin (g / 2) *
        (noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A) ≤
      cos (g / 2) * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A) := by
    have h2' : √2 * (sin (g / 2) *
          (noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A)) ≤
        √2 * (cos (g / 2) *
          (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A)) := by
      simpa only [mul_assoc] using h2
    exact le_of_mul_le_mul_left h2' (Real.sqrt_pos.2 (by norm_num))
  rw [cot_eq_cos_div_sin, div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith [h3]

theorem cor_deficit_cos_le_mul {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {g : ℝ} (hg0 : 0 < g) (hg : g ≤ π / 2)
    {k : ℕ} (hk : 1 ≤ k) (hk0 : 0 ≤ cos (k * g)) (hkg : cos (k * g) ≤ cos g) (hg1 : cos g < 1)
    (hkπ : π < k * g) :
    noiseStability (cos (k * g)) (halfSpace u b) - noiseStability (cos (k * g)) A ≤
      k * (noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A) := by
  have ha := cor_deficit_cos_le_cot hA hu hb hg0 hg hk0 hkg hg1
  have hΔ : 0 ≤ noiseStability (cos g) (halfSpace u b) - noiseStability (cos g) A :=
    sub_nonneg.2 (borell_noise_stability hA hu hb ⟨hk0.trans hkg, hg1⟩)
  have hs : 0 < sin (g / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 < cos (g / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htan := lt_tan (x := g / 2) (by linarith) (by linarith [pi_pos])
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at htan
  have hkg2 : 1 < k * g / 2 := by linarith [pi_gt_three]
  have hcot : cot (g / 2) < k := by
    rw [cot_eq_cos_div_sin, div_lt_iff₀ hs]
    nlinarith [mul_lt_mul_of_pos_left htan (by linarith : (0 : ℝ) < k),
      mul_lt_mul_of_pos_right hkg2 hc]
  calc _ ≤ _ := ha
    _ ≤ _ := mul_le_mul_of_nonneg_right hcot.le hΔ

theorem noiseStability_sub_le_of_measureReal_eq {B C : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : (γ[n]).real B = (γ[n]).real C)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    noiseStability ρ C - noiseStability ρ B ≤ (γ[n]).real (B ∆ C) := by
  have hρ : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  rw [noiseStability_sub_noiseStability hB hC hρ]
  have hf := (linearGrowth_indicator hC).sub (linearGrowth_indicator hB)
  have h2 := integral_mul_ornsteinUhlenbeck_nonneg hf ⟨hρ0, hρ1⟩
  beta_reduce at h2
  have hiC := (linearGrowth_indicator hC).integrable
  have hiB := (linearGrowth_indicator hB).integrable
  have hiD := (linearGrowth_indicator (hB.symmDiff hC)).integrable
  have hiCB : Integrable (fun x ↦ C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      B.indicator 1 x) (γ[n]) := hiC.sub hiB
  have hiS : Integrable (fun x ↦ (B ∆ C).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x +
      (C.indicator 1 x - B.indicator 1 x)) (γ[n]) := hiD.add hiCB
  have h1 : ∫ x, (C.indicator 1 x - B.indicator 1 x) * ornsteinUhlenbeck ρ (C.indicator 1) x
      ∂γ[n] ≤ ∫ x, ((B ∆ C).indicator 1 x + (C.indicator 1 x - B.indicator 1 x)) / 2
        ∂γ[n] := by
    refine integral_mono (hf.integrable_mul (linearGrowth_ornsteinUhlenbeck
      (linearGrowth_indicator hC) (abs_le.2 hρ))) (hiS.div_const 2) fun x ↦ ?_
    have hT := ornsteinUhlenbeck_indicator_mem_Icc hC ρ x
    rw [← abs_indicator_sub_indicator]
    rcases le_total 0 (C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - B.indicator 1 x)
      with h | h
    · rw [abs_of_nonneg h]
      nlinarith [hT.1, hT.2]
    · rw [abs_of_nonpos h]
      nlinarith [hT.1, hT.2]
  rw [integral_div, integral_add hiD hiCB, integral_sub hiC hiB,
    integral_indicator_one (hB.symmDiff hC), integral_indicator_one hC,
    integral_indicator_one hB] at h1
  linarith

theorem deficit_Icc_union_Iic_le_two {t : ℝ} (ht : 0 < t) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ≤
      2 * (gaussianReal 0 1).real (Ioi t) := by
  have h := noiseStability_sub_le_of_measureReal_eq (measurableSet_Icc_union_Iic t)
    (measurableSet_halfSpace e₀ 0) (stdGaussian_real_halfSpace_eq_Icc_union_Iic ht).symm
    hρ0 hρ1.le
  rwa [stdGaussian_real_symmDiff_Icc_union_Iic ht] at h

theorem deficit_Icc_union_Iic_le_two_mul {t : ℝ} (ht : 2 ≤ t) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ≤
      2 * (‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
        ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2) *
      (√(log (exp 1 / (‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
        ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2))))⁻¹ := by
  have ht0 : 0 < t := by linarith
  rw [barycentreDeficit_Icc_union_Iic ht0]
  have h1 := deficit_Icc_union_Iic_le_two ht0 hρ0 hρ1
  have h2 := gaussianReal_real_Ioi_le ht0
  have hε := barycentreDeficit_mem_Icc ht
  have hφ := phi_pos t
  have hεpos : 0 < 4 * phi t * (phi 0 - phi t) := lt_of_lt_of_le hφ hε.1
  have hℓ := log_div_barycentreDeficit_le ht
  have hφ0 := phi_zero_le_half
  have hφt := phi_le t
  have hlog : 0 < log (exp 1 / (4 * phi t * (phi 0 - phi t))) := by
    refine Real.log_pos ?_
    rw [one_lt_div hεpos]
    linarith [add_one_le_exp (1 : ℝ)]
  have hsq : √(log (exp 1 / (4 * phi t * (phi 0 - phi t)))) ≤ t := by
    calc √(log (exp 1 / (4 * phi t * (phi 0 - phi t)))) ≤ √(t ^ 2) := Real.sqrt_le_sqrt hℓ
      _ = t := Real.sqrt_sq ht0.le
  have h3 := inv_anti₀ (Real.sqrt_pos.2 hlog) hsq
  have h4 : phi t / t ≤ 4 * phi t * (phi 0 - phi t) * t⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hε.1 (inv_nonneg.2 ht0.le)
  calc _ ≤ 2 * (gaussianReal 0 1).real (Ioi t) := h1
    _ ≤ 2 * (4 * phi t * (phi 0 - phi t) * t⁻¹) := by linarith
    _ = 2 * (4 * phi t * (phi 0 - phi t)) * t⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)

theorem cor_tail_deficit_le_two {t : ℝ} (ht : 0 < t) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ≤
      2 * (gaussianReal 0 1).real (Ioi t) ∧
    (2 ≤ t → noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ≤
      2 * (‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
        ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2) *
      (√(log (exp 1 / (‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
        ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2))))⁻¹) :=
  ⟨deficit_Icc_union_Iic_le_two ht hρ0 hρ1, fun h2 ↦ deficit_Icc_union_Iic_le_two_mul h2 hρ0 hρ1⟩

theorem cor_not_monotoneOn_deficit_div {k : ℝ → ℝ}
    (hk : Tendsto (fun ρ ↦ k ρ / ρ) (𝓝[>] 0) (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' ∈ Ioc 0 (min δ 1), (∀ ρ ∈ Ioo 0 δ', 0 < k ρ) ∧ ∃ T : ℝ, ∀ t ≥ T,
      ¬ MonotoneOn (fun ρ ↦ (noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}) / k ρ)
        (Ioo 0 δ') := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), k r / r ∈ Ioi (0 : ℝ) :=
    hk (Ioi_mem_nhds (by norm_num))
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < k r := by
    filter_upwards [hev, self_mem_nhdsWithin] with r h hr
    have hr0 : 0 < r := hr
    have h1 : 0 < k r / r := h
    have h2 := mul_pos h1 hr0
    rwa [div_mul_cancel₀ _ hr0.ne'] at h2
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpos
  have hu0 : 0 < u := hu
  have hδ' : 0 < min u (min δ 1) := lt_min hu0 (lt_min hδ one_pos)
  refine ⟨min u (min δ 1), ⟨hδ', min_le_right _ _⟩,
    fun ρ hρ ↦ hsub ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩, ?_⟩
  exact Filter.eventually_atTop.1 (eventually_not_monotoneOn_deficit_div hk hδ')

end P0016Barycentre
