module

public import P0042.Theorems

public section

namespace P0042

open B0124 MeasureTheory ProbabilityTheory Real Set
open B0070 (ornsteinUhlenbeck)

theorem integral_div_rpow_rpow {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} (h0 : ∀ x, 0 ≤ h x)
    {B p : ℝ} (hB : 0 < B) (hp : 0 < p) :
    (∫ x, (h x / B) ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) =
      (∫ x, h x ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) / B := by
  have e : ∀ x, (h x / B) ^ p = h x ^ p / B ^ p := fun x ↦ div_rpow (h0 x) hB.le p
  simp only [e]
  rw [integral_div, div_rpow (integral_nonneg fun x ↦ rpow_nonneg (h0 x) p)
    (rpow_nonneg hB.le p), ← rpow_mul hB.le, mul_one_div_cancel hp.ne', rpow_one]

theorem reverse_hc_bounded_of_nonneg {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {a B : ℝ} (ha : 0 < a) (hfI : ∀ x, f x ∈ Icc a B)
    (hgI : ∀ x, g x ∈ Icc a B) {p : ℝ} (hp0 : 0 < p) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1 - p) :
    (∫ x, f x ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) *
        (∫ x, g x ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) ≤
      ∫ x, f x * ornsteinUhlenbeck ρ g x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hB : 0 < B := ha.trans_le ((hfI 0).1.trans (hfI 0).2)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ ha.le.trans (hfI x).1
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ ha.le.trans (hgI x).1
  have hI : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ x, h x ∈ Icc a B) →
      ∀ z, (h z / B) ^ p ∈ Icc ((a / B) ^ p) 1 := by
    intro h hh z
    exact ⟨rpow_le_rpow (div_nonneg ha.le hB.le)
        ((div_le_div_iff_of_pos_right hB).2 (hh z).1) hp0.le,
      rpow_le_one (div_nonneg (ha.le.trans (hh z).1) hB.le) ((div_le_one hB).2 (hh z).2)
        hp0.le⟩
  have h1p : 0 < 1 - p := by linarith
  have hs : √(ρ / (1 - p)) ∈ Ico (0 : ℝ) 1 :=
    ⟨sqrt_nonneg _, (sqrt_lt' one_pos).2 (by rw [one_pow]; exact (div_lt_one h1p).2 hρ1)⟩
  have hss : √(ρ / (1 - p)) * ((1 - p) * √(ρ / (1 - p))) = ρ := by
    rw [mul_left_comm, mul_self_sqrt (div_nonneg hρ0 h1p.le), mul_div_assoc', mul_comm,
      mul_div_assoc, div_self h1p.ne', mul_one]
  have hα : 1 ≤ 1 / p := (le_div_iff₀ hp0).2 (by linarith)
  have hαr : 1 / p * (1 - p) ≤ 1 / p - 1 :=
    le_of_eq (by rw [mul_sub, mul_one, one_div_mul_cancel hp0.ne'])
  have h := reverse_hypercontractivity_of_mem_Icc (F := fun x ↦ (f x / B) ^ p)
    (G := fun x ↦ (g x / B) ^ p) ((hf.div_const B).pow_const p) ((hg.div_const B).pow_const p)
    (rpow_pos_of_pos (div_pos ha hB) p) (hI hfI) (hI hgI) hα ⟨h1p.le, by linarith⟩ hαr hs
  rw [hss] at h
  have e : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ x, 0 ≤ h x) →
      ∀ x, ((h x / B) ^ p) ^ (1 / p) = h x / B :=
    fun hh x ↦ by rw [← rpow_mul (div_nonneg (hh x) hB.le), mul_one_div_cancel hp0.ne', rpow_one]
  simp only [e hf0, e hg0] at h
  rw [integral_div_rpow_rpow hf0 hB hp0, integral_div_rpow_rpow hg0 hB hp0] at h
  have hR : ∫ y, f y / B * ornsteinUhlenbeck ρ (fun x ↦ g x / B) y
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (∫ y, f y * ornsteinUhlenbeck ρ g y ∂stdGaussian (EuclideanSpace ℝ (Fin n))) / (B * B) := by
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    show f y / B * ornsteinUhlenbeck ρ (fun x ↦ g x / B) y =
      f y * ornsteinUhlenbeck ρ g y / (B * B)
    have hgB : (fun x ↦ g x / B) = fun x ↦ B⁻¹ * g x := funext fun x ↦ div_eq_inv_mul _ _
    rw [hgB, B0070.ornsteinUhlenbeck_const_mul]
    ring
  rw [hR, div_mul_div_comm] at h
  exact (div_le_div_iff_of_pos_right (mul_pos hB hB)).1 h

theorem cor_reverse_hc_bounded {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {a B : ℝ} (ha : 0 < a) (hfI : ∀ x, f x ∈ Icc a B)
    (hgI : ∀ x, g x ∈ Icc a B) {p : ℝ} (hp0 : 0 < p) {ρ : ℝ} :
    (0 ≤ ρ → ρ < 1 - p →
      (∫ x, f x ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) *
          (∫ x, g x ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) ≤
        ∫ x, f x * ornsteinUhlenbeck ρ g x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
    (-(1 - p) < ρ → ρ ≤ 0 →
      (∫ x, f x ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) *
          (∫ x, g x ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ (1 / p) ≤
        ∫ x, f x * ornsteinUhlenbeck ρ (fun z ↦ g (-z)) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨reverse_hc_bounded_of_nonneg hf hg ha hfI hgI hp0, fun h1 h2 ↦ ?_⟩
  have e : ∀ x, ornsteinUhlenbeck ρ (fun z ↦ g (-z)) x = ornsteinUhlenbeck (-ρ) g x :=
    fun x ↦ (ornsteinUhlenbeck_neg hg ρ x).symm
  simp only [e]
  exact reverse_hc_bounded_of_nonneg hf hg ha hfI hgI hp0 (by linarith) (by linarith)

end P0042
