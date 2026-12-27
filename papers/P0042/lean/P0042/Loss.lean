module

public import P0042.Simplex
public import P0042.HalfSpace
public import Mathlib.Analysis.Calculus.LHopital

public section

namespace P0042

open B0124 MeasureTheory ProbabilityTheory Real Set Filter Topology
open B0070 (noiseStability halfSpace halfSpaceNoiseStability)

theorem tendsto_mul_gaussianTail_div_phi :
    Tendsto (fun t ↦ t * gaussianTail t / phi t) atTop (𝓝 1) := by
  have h := tendsto_phi_div_mul_gaussianTail.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun t ↦ inv_div _ _

theorem ratio_identity (P Q Q' E x κ D : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) (hE : E ≠ 0) (hx : x ≠ 0)
    (hκ : κ ≠ 0) (hD : D ≠ 0) :
    κ * x * Q' / (P * E) * (P / (x * Q)) * (D / P)⁻¹ / κ =
      -(2 * (P * Q')) / -(2 * Q * E * D) := by
  rw [neg_div_neg_eq]
  field_simp

theorem tendsto_halfSpaceNoiseStability_div {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    Tendsto (fun b ↦ halfSpaceNoiseStability ρ (gaussianTail b) /
      (gaussianTail b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2))) atTop
      (𝓝 ((1 + ρ) ^ 2 / √(1 - ρ ^ 2))) := by
  have hρ : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ1, hρ2⟩
  have h1ρ : 0 < 1 + ρ := by linarith
  have hσ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hσ2
  have hσsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hσ2.le
  have hκ : 0 < (1 - ρ) / √(1 - ρ ^ 2) := div_pos (by linarith) hσ
  have hμ1 : ρ / (1 + ρ) < 1 := (div_lt_one h1ρ).2 (by linarith)
  have hkey : (1 - ρ) ^ 2 / (1 - ρ ^ 2) = (1 - ρ) / (1 + ρ) := by
    rw [div_eq_div_iff hσ2.ne' h1ρ.ne']
    ring
  have hφκ : ∀ x, phi ((1 - ρ) / √(1 - ρ ^ 2) * x) = phi x * exp (ρ / (1 + ρ) * x ^ 2) := by
    intro x
    rw [phi_eq_mul_exp x]
    congr 2
    rw [mul_pow, div_pow, hσsq, hkey]
    linear_combination (-(x ^ 2 / 2)) * mul_inv_cancel₀ h1ρ.ne'
  have hfeq : ∀ t, halfSpaceNoiseStability ρ (gaussianTail t) = upperOrthantProbability ρ t t :=
    fun t ↦ by rw [gaussianTail_eq_one_sub_normalCdf, upperOrthantProbability_self hρ]
  have hN : ∀ x, HasDerivAt (fun t ↦ halfSpaceNoiseStability ρ (gaussianTail t))
      (-(2 * (phi x * gaussianTail ((1 - ρ) / √(1 - ρ ^ 2) * x)))) x := by
    intro x
    have h := hasDerivAt_upperOrthantProbability_comp (hasDerivAt_const x ρ) (hasDerivAt_id' x)
      (hasDerivAt_id' x) hρ
    rw [show (fun t ↦ halfSpaceNoiseStability ρ (gaussianTail t)) =
      fun t ↦ upperOrthantProbability ρ t t from funext hfeq]
    refine h.congr_deriv ?_
    rw [show (x - ρ * x) / √(1 - ρ ^ 2) = (1 - ρ) / √(1 - ρ ^ 2) * x by ring,
      ← gaussianTail_eq_one_sub_normalCdf, show B0070.phi x = phi x from rfl]
    ring
  have hG : ∀ x, HasDerivAt (fun t ↦ gaussianTail t ^ 2 * exp (ρ / (1 + ρ) * t ^ 2))
      (-(2 * gaussianTail x * exp (ρ / (1 + ρ) * x ^ 2) *
        (phi x - ρ / (1 + ρ) * x * gaussianTail x))) x := by
    intro x
    have h := ((hasDerivAt_gaussianTail x).pow 2).mul
      (((hasDerivAt_pow 2 x).const_mul (ρ / (1 + ρ))).exp)
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    ring
  have hD : ∀ x, 0 < x → 0 < phi x - ρ / (1 + ρ) * x * gaussianTail x := by
    intro x hx
    have hp := phi_pos x
    have hq := gaussianTail_pos x
    have hxq : x * gaussianTail x ≤ phi x := by
      have h := gaussianTail_le_phi_div hx
      rw [le_div_iff₀ hx] at h
      linarith
    rcases le_or_gt (ρ / (1 + ρ)) 0 with hμ | hμ
    · nlinarith [mul_pos hx hq]
    · nlinarith [mul_le_mul_of_nonneg_left hxq hμ.le, mul_pos (sub_pos.2 hμ1) hp]
  have hG'ne : ∀ᶠ x in atTop, -(2 * gaussianTail x * exp (ρ / (1 + ρ) * x ^ 2) *
      (phi x - ρ / (1 + ρ) * x * gaussianTail x)) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact neg_ne_zero.2 (mul_pos (mul_pos (mul_pos two_pos (gaussianTail_pos x)) (exp_pos _))
      (hD x hx)).ne'
  have hftop : Tendsto (fun t ↦ halfSpaceNoiseStability ρ (gaussianTail t)) atTop (𝓝 0) := by
    have h := ((B0070.continuous_halfSpaceNoiseStability hρ).tendsto 0).comp
      tendsto_gaussianTail_atTop
    rw [B0070.halfSpaceNoiseStability_of_nonpos le_rfl] at h
    exact h
  have hgtop : Tendsto (fun t ↦ gaussianTail t ^ 2 * exp (ρ / (1 + ρ) * t ^ 2)) atTop (𝓝 0) := by
    have hup := tendsto_phi_atTop.mul (tendsto_phi_atTop.comp (tendsto_id.const_mul_atTop hκ))
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun t ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hq := gaussianTail_nonneg t
    have hqp : gaussianTail t ≤ phi t :=
      (gaussianTail_le_phi_div (by linarith)).trans (div_le_self (phi_pos t).le ht)
    calc gaussianTail t ^ 2 * exp (ρ / (1 + ρ) * t ^ 2) ≤
        phi t ^ 2 * exp (ρ / (1 + ρ) * t ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqp 2) (exp_pos _).le
      _ = phi t * phi ((1 - ρ) / √(1 - ρ ^ 2) * id t) := by rw [id_eq, hφκ]; ring
  have hR := tendsto_mul_gaussianTail_div_phi
  have hRk := hR.comp (tendsto_id.const_mul_atTop hκ)
  have hW1 : Tendsto (fun x ↦ (phi x - ρ / (1 + ρ) * x * gaussianTail x) / phi x) atTop
      (𝓝 (1 - ρ / (1 + ρ))) := by
    have h := (hR.const_mul (ρ / (1 + ρ))).const_sub 1
    rw [mul_one] at h
    refine h.congr fun x ↦ ?_
    show 1 - ρ / (1 + ρ) * (x * gaussianTail x / phi x) =
      (phi x - ρ / (1 + ρ) * x * gaussianTail x) / phi x
    rw [sub_div, div_self (phi_pos x).ne']
    ring
  have hW := hW1.inv₀ (sub_pos.2 hμ1).ne'
  have hprod := ((hRk.mul tendsto_phi_div_mul_gaussianTail).mul hW).div_const
    ((1 - ρ) / √(1 - ρ ^ 2))
  have hlim : 1 * 1 * (1 - ρ / (1 + ρ))⁻¹ / ((1 - ρ) / √(1 - ρ ^ 2)) =
      (1 + ρ) ^ 2 / √(1 - ρ ^ 2) := by
    have e : 1 - ρ / (1 + ρ) = (1 + ρ)⁻¹ := by
      linear_combination (-1 : ℝ) * mul_inv_cancel₀ h1ρ.ne'
    rw [e, inv_inv, one_mul, one_mul, div_div_eq_mul_div,
      div_eq_div_iff (sub_pos.2 hρ2).ne' hσ.ne']
    linear_combination (1 + ρ) * hσsq
  rw [hlim] at hprod
  have hdiv : Tendsto (fun x ↦ -(2 * (phi x * gaussianTail ((1 - ρ) / √(1 - ρ ^ 2) * x))) /
      -(2 * gaussianTail x * exp (ρ / (1 + ρ) * x ^ 2) *
        (phi x - ρ / (1 + ρ) * x * gaussianTail x))) atTop
      (𝓝 ((1 + ρ) ^ 2 / √(1 - ρ ^ 2))) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp_apply, id_eq]
    rw [hφκ x]
    exact ratio_identity _ _ _ _ _ _ _ (phi_pos x).ne' (gaussianTail_pos x).ne' (exp_pos _).ne'
      hx.ne' hκ.ne' (hD x hx).ne'
  exact HasDerivAt.lhopital_zero_atTop (Eventually.of_forall hN) (Eventually.of_forall hG)
    hG'ne hftop hgtop hdiv

theorem cor_borell_loss {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    Tendsto (fun k : ℕ ↦ k * halfSpaceNoiseStability ρ (1 / k) * Gamma (1 + 1 / (1 + ρ)) ^ 2 /
      simplexConstant ρ k) atTop (𝓝 1) := by
  obtain ⟨b, hb⟩ := exists_threshold
  have h1ρ : 0 < 1 + ρ := by linarith
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have ha : 0 < 1 / (1 + ρ) := one_div_pos.2 h1ρ
  have hΓ : Gamma (1 + 1 / (1 + ρ)) = 1 / (1 + ρ) * Gamma (1 / (1 + ρ)) := by
    rw [add_comm, Real.Gamma_add_one ha.ne']
  have hA := (tendsto_halfSpaceNoiseStability_div hρ1 hρ2).comp (tendsto_threshold hb)
  have hR := tendsto_simplexConstant_ratio hρ1 hρ2 hb
  have h := (hA.mul hR).mul_const (√(1 - ρ ^ 2) / (1 + ρ) ^ 2)
  have hlim : (1 + ρ) ^ 2 / √(1 - ρ ^ 2) * 1 * (√(1 - ρ ^ 2) / (1 + ρ) ^ 2) = 1 := by
    field_simp
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hck := (simplexConstant_pos hρ1 hρ2 hk).ne'
  simp only [Function.comp_apply]
  rw [hb k hk, hΓ]
  field_simp

theorem cor_borell_loss_halfSpace {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖u‖ = 1 →
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (halfSpace u b) = 1 / k →
      |k * noiseStability ρ (halfSpace u b) * Gamma (1 + 1 / (1 + ρ)) ^ 2 /
        simplexConstant ρ k - 1| ≤ ε := by
  filter_upwards [(cor_borell_loss hρ1 hρ2).eventually (Metric.closedBall_mem_nhds 1 hε)]
    with k hk d u b hu hH
  rw [noiseStability_halfSpace_of_mem_Ioo hu b ⟨hρ1, hρ2⟩, hH]
  have h := Metric.mem_closedBall.1 hk
  rwa [Real.dist_eq] at h

end P0042
