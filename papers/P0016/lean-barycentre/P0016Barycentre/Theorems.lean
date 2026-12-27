module

public import B0130.Verify
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace P0016Barycentre

open B0070 B0130 MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff

theorem cor_tail_low_correlation : B0130.Statements.BorellDeficitMonotonicityFailure := B0130.R0318

theorem thm_comparison_factor : B0130.Statements.BorellDeficitComparisonFactor := B0130.R0319

theorem thm_barycentre : B0130.Statements.BarycentreDeficitBound := B0130.R0320

variable {n : ℕ}

theorem cor_comparison_sqrt_two {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hρ : ρ < 1) :
    √(1 - ρ) * (noiseStability r (halfSpace u b) - noiseStability r A) ≤
      √2 * √(1 - r) * (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
  have h := noiseStability_deficit_le_sqrt hA hu hb hr hrρ hρ
  have hB := borell_noise_stability hA hu hb ⟨hr.trans hrρ, hρ⟩
  have hΔ : 0 ≤ noiseStability ρ (halfSpace u b) - noiseStability ρ A := sub_nonneg.2 hB
  have hs : √(1 + ρ - 2 * r) ≤ √2 * √(1 - r) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  calc _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hΔ

theorem cor_deficit_div_le {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hρ : ρ < 1) :
    (noiseStability r (halfSpace u b) - noiseStability r A) / (1 - r) ≤
      (noiseStability ρ (halfSpace u b) - noiseStability ρ A) / (1 - ρ) :=
  noiseStability_deficit_div_le hA hu hb hr hrρ hρ

theorem cor_deficit_div_monotoneOn {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) :
    MonotoneOn (fun ρ ↦ (noiseStability ρ (halfSpace u b) - noiseStability ρ A) / (1 - ρ))
      (Ico 0 1) :=
  fun _ hr _ hρ hrρ ↦ noiseStability_deficit_div_le hA hu hb hr.1 hrρ hρ.2

theorem cor_comparison_factor_diagonal (ρ D : ℝ) :
    √(1 + ρ - 2 * ρ) * D = √(1 - ρ) * D := by
  rw [show (1 : ℝ) + ρ - 2 * ρ = 1 - ρ by ring]

theorem cor_transfer_factor {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A) (hA1 : (γ[n]).real A < 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hdir : ∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r ρ : ℝ} (hr0 : 0 < r) (hrρ : r ≤ ρ)
    (hρ1 : ρ < 1) :
    (2 ^ 20)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * √(1 - r) *
        √(1 - ρ) * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x ∂γ[n] ≤
      √((1 + ρ - 2 * r) / (1 - r)) *
        (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
  have hR := robust_noise_stability n
  dsimp only at hR
  obtain ⟨h1, -, -⟩ := hR A u b r hA hA0 hA1 hu hdir hb hr0 (by linarith)
  have h2 := noiseStability_deficit_le_sqrt hA hu hb hr0.le hrρ hρ1
  have h1r : 0 < 1 - r := by linarith
  have hs : 0 < √(1 - r) := Real.sqrt_pos.2 h1r
  have hsr : √(1 - r) * √(1 - r) = 1 - r := Real.mul_self_sqrt h1r.le
  have hK : √((1 + ρ - 2 * r) / (1 - r)) * √(1 - r) = √(1 + ρ - 2 * r) := by
    rw [← Real.sqrt_mul (div_nonneg (by linarith) h1r.le), div_mul_cancel₀ _ h1r.ne']
  rw [← hsr] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (1 - ρ))
  have key : √(1 - r) * ((2 ^ 20)⁻¹ * min ((γ[n]).real A) (1 - (γ[n]).real A) *
      (1 + |b|)⁻¹ * √(1 - r) * √(1 - ρ) *
        ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x ∂γ[n]) ≤
      √(1 - r) * (√((1 + ρ - 2 * r) / (1 - r)) *
        (noiseStability ρ (halfSpace u b) - noiseStability ρ A)) := by
    have e : √(1 - r) * (√((1 + ρ - 2 * r) / (1 - r)) *
        (noiseStability ρ (halfSpace u b) - noiseStability ρ A)) =
        √(1 + ρ - 2 * r) * (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
      rw [← hK]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key hs

theorem cor_barycentre_eldan_range {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2)
    (hε : ‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2 < exp (-1 / ρ)) :
    (2 ^ 19)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) *
        (‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2) *
        |log (‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2)|⁻¹ ≤
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  have h := barycentre_deficit_bound hA hu hb hρ0.le hρ1
  set ε := ‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2
  have hρne : ρ ≠ 0 := hρ0.ne'
  have hlogε : log ε < -1 / ρ := by
    have h0 := Real.log_lt_log hε0 hε
    rwa [Real.log_exp] at h0
  have h1 : ρ * log ε < -1 := by
    have h2 := mul_lt_mul_of_pos_left hlogε hρ0
    have h3 : ρ * (-1 / ρ) = -1 := by field_simp
    linarith
  have hLpos : 0 < -log ε := by nlinarith
  have hL1 : 1 < -log ε := by nlinarith [mul_pos (sub_pos.2 hρ1) hLpos]
  have habs : |log ε| = -log ε := abs_of_neg (by linarith)
  have hℓ : log (exp 1 / ε) = 1 - log ε := by
    rw [Real.log_div (exp_ne_zero 1) hε0.ne', Real.log_exp]
  have hℓpos : 0 < log (exp 1 / ε) := by rw [hℓ]; linarith
  have hmin1 : (2 * -log ε)⁻¹ ≤ ρ := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hsq : √(log (exp 1 / ε)) ≤ 2 * -log ε := by
    calc √(log (exp 1 / ε)) ≤ √((2 * -log ε) ^ 2) := Real.sqrt_le_sqrt (by rw [hℓ]; nlinarith)
      _ = 2 * -log ε := Real.sqrt_sq (by linarith)
  have hmin2 : (2 * -log ε)⁻¹ ≤ (√(log (exp 1 / ε)))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hℓpos) hsq
  have hmin : (2 * -log ε)⁻¹ ≤ min ρ (√(log (exp 1 / ε)))⁻¹ := le_min hmin1 hmin2
  have hK : 0 ≤ (2 ^ 18)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) := by positivity
  rw [habs]
  calc (2 ^ 19)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) * ε * (-log ε)⁻¹ =
        (2 ^ 18)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) * (2 * -log ε)⁻¹ * ε := by
        ring
    _ ≤ (2 ^ 18)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) *
        min ρ (√(log (exp 1 / ε)))⁻¹ * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hK) hε0.le
    _ ≤ _ := h

theorem cor_barycentre_bound_at_zero (b ε : ℝ) :
    (2 ^ 18)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - 0) *
      min 0 (√(log (exp 1 / ε)))⁻¹ * ε = 0 := by
  rw [min_eq_left (inv_nonneg.2 (Real.sqrt_nonneg _))]
  ring

theorem cor_barycentre_bound_at_eps_zero (b ρ : ℝ) :
    (2 ^ 18)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) *
      min ρ (√(log (exp 1 / 0)))⁻¹ * 0 = 0 :=
  mul_zero _

theorem log_div_barycentreDeficit_ge {t : ℝ} (ht : 2 ≤ t) :
    t ^ 2 / 2 ≤ log (exp 1 / (4 * phi t * (phi 0 - phi t))) := by
  have hε := barycentreDeficit_mem_Icc ht
  have hεpos : 0 < 4 * phi t * (phi 0 - phi t) := lt_of_lt_of_le (phi_pos t) hε.1
  have hφ : phi t = phi 0 * exp (-t ^ 2 / 2) := by
    unfold phi
    simp
  have hφ0 := phi_zero_le_half
  have hup : 4 * phi t * (phi 0 - phi t) ≤ exp (-t ^ 2 / 2) := by
    calc 4 * phi t * (phi 0 - phi t) ≤ 2 * phi t := hε.2
      _ = 2 * phi 0 * exp (-t ^ 2 / 2) := by rw [hφ]; ring
      _ ≤ 2 * (1 / 2) * exp (-t ^ 2 / 2) := by gcongr
      _ = exp (-t ^ 2 / 2) := by ring
  have h2 : exp (t ^ 2 / 2) ≤ exp 1 / (4 * phi t * (phi 0 - phi t)) := by
    rw [le_div_iff₀ hεpos]
    calc exp (t ^ 2 / 2) * (4 * phi t * (phi 0 - phi t)) ≤
          exp (t ^ 2 / 2) * exp (-t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hup (exp_pos _).le
      _ = 1 := by rw [← exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring, exp_zero]
      _ ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc t ^ 2 / 2 = log (exp (t ^ 2 / 2)) := (log_exp _).symm
    _ ≤ _ := log_le_log (exp_pos _) h2

theorem tendsto_log_div_barycentreDeficit :
    Tendsto (fun t : ℝ ↦ log (exp 1 / (4 * phi t * (phi 0 - phi t)))) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop 2] with t ht
  exact log_div_barycentreDeficit_ge ht

local notation "e₀" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem cor_barycentre_power_optimal {α : ℝ} (hα : α < 1 / 2) {c : ℝ} (hc : 0 < c) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ᶠ t in atTop,
      noiseStability ρ (halfSpace e₀ 0) -
          noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} <
        c * (‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
          ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2) *
        log (exp 1 / (‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
          ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2)) ^
          (-α) := by
  have hβ : 0 < 1 / 2 - α := by linarith
  have hR := (tendsto_rpow_atTop hβ).comp tendsto_log_div_barycentreDeficit
  filter_upwards [eventually_ge_atTop 2, hR.eventually_gt_atTop (4 / c)] with t ht hM
  have ht0 : 0 < t := by linarith
  have h1 := deficit_Icc_union_Iic_le_mul ht hρ0 hρ1
  rw [barycentreDeficit_Icc_union_Iic ht0] at h1 ⊢
  set ε := 4 * phi t * (phi 0 - phi t)
  set ℓ := log (exp 1 / ε)
  have hεpos : 0 < ε := lt_of_lt_of_le (phi_pos t) (barycentreDeficit_mem_Icc ht).1
  have hℓ2 : t ^ 2 / 2 ≤ ℓ := log_div_barycentreDeficit_ge ht
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (by nlinarith) hℓ2
  have hM' : 4 / c < ℓ ^ (1 / 2 - α) := hM
  have e1 : ℓ ^ (1 / 2 - α) = √ℓ * ℓ ^ (-α) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hℓpos]
    congr 1
  rw [e1, div_lt_iff₀ hc] at hM'
  have key : 4 < c * (√ℓ * ℓ ^ (-α)) := by
    linarith [mul_comm c (√ℓ * ℓ ^ (-α))]
  have hs : 0 < √ℓ := Real.sqrt_pos.2 hℓpos
  have h5 : ε * 4 < ε * (c * (√ℓ * ℓ ^ (-α))) := mul_lt_mul_of_pos_left key hεpos
  have h6 : 4 * ε * (√ℓ)⁻¹ < c * ε * ℓ ^ (-α) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hs]
    calc 4 * ε = ε * 4 := by ring
      _ < ε * (c * (√ℓ * ℓ ^ (-α))) := h5
      _ = c * ε * ℓ ^ (-α) * √ℓ := by ring
  exact lt_of_le_of_lt h1 h6

end P0016Barycentre
