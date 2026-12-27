module

public import P0035.Theorems
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace P0035

open Finset Matrix B0088

theorem sum_mul_negativeType_nonpos {G : Type*} [Group G] [Fintype G] {d : G → ℝ}
    (hd : IsNegativeType d) (c : G → ℝ) (hc : ∑ a, c a = 0) :
    ∑ a, ∑ b, c a * c b * d (a⁻¹ * b) ≤ 0 := by
  by_contra hpos'
  have hpos := not_le.mp hpos'
  obtain ⟨D, hD⟩ : ∃ D, ∑ a, ∑ b, c a * c b * d (a⁻¹ * b) = D := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, ∑ a, ∑ b, |c a * c b| * d (a⁻¹ * b) ^ 2 = M := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, ∑ g, d g = S := ⟨_, rfl⟩
  rw [hD] at hpos
  have hd0 : ∀ g, 0 ≤ d g := hd.nonneg
  have hM0 : 0 ≤ M := by
    rw [← hM]
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hdS : ∀ g, d g ≤ S := fun g => by
    rw [← hS]
    exact single_le_sum (f := d) (fun g _ => hd0 g) (mem_univ g)
  have hS0 : 0 ≤ S := (hd0 1).trans (hdS 1)
  obtain ⟨t, ht⟩ : ∃ t, t = min (1 / (S + 1)) (D / (M + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (div_pos one_pos (by linarith)) (div_pos hpos (by linarith))
  have ht1 : ∀ g, t * d g ≤ 1 := fun g => by
    have h1 : t ≤ 1 / (S + 1) := by
      rw [ht]
      exact min_le_left _ _
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left (show d g ≤ S + 1 by linarith [hdS g]) ht0.le
    linarith
  have htM : t * M < D := by
    have h1 : t ≤ D / (M + 1) := by
      rw [ht]
      exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have hterm : ∀ a b, c a * gaussianKernel t d a b * c b ≤
      c a * c b - t * (c a * c b * d (a⁻¹ * b)) + t ^ 2 * (|c a * c b| * d (a⁻¹ * b) ^ 2) := by
    intro a b
    rw [gaussianKernel_apply]
    have hy0 : 0 ≤ t * d (a⁻¹ * b) := mul_nonneg ht0.le (hd0 _)
    have hy1 : |-(t * d (a⁻¹ * b))| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg hy0]
      exact ht1 _
    have hR := Real.abs_exp_sub_one_sub_id_le hy1
    have hcR : c a * c b * (Real.exp (-(t * d (a⁻¹ * b))) - 1 - -(t * d (a⁻¹ * b))) ≤
        |c a * c b| * (-(t * d (a⁻¹ * b))) ^ 2 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
    linarith
  have hsum : ∑ a, ∑ b, c a * gaussianKernel t d a b * c b ≤
      ∑ a, ∑ b, (c a * c b - t * (c a * c b * d (a⁻¹ * b)) +
        t ^ 2 * (|c a * c b| * d (a⁻¹ * b) ^ 2)) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => hterm a b
  have hR : ∑ a, ∑ b, (c a * c b - t * (c a * c b * d (a⁻¹ * b)) +
        t ^ 2 * (|c a * c b| * d (a⁻¹ * b) ^ 2)) =
      (∑ a, c a) * (∑ b, c b) - t * D + t ^ 2 * M := by
    rw [sum_mul_sum, ← hD, ← hM]
    simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
  have hQ := quadratic_nonneg_of_posSemidef (hd.2.2 t ht0.le) c
  rw [hR, hc] at hsum
  nlinarith [mul_pos ht0 (sub_pos.mpr htM)]

theorem posSemidef_centeredKernel {G : Type*} [Group G] [Fintype G] {d : G → ℝ}
    (hd : IsNegativeType d) :
    (Matrix.of fun a b : G => (d a + d b - d (a⁻¹ * b)) / 2).PosSemidef := by
  classical
  refine posSemidef_of_quadratic (fun a b => ?_) fun c => ?_
  · simp only [of_apply]
    rw [show b⁻¹ * a = (a⁻¹ * b)⁻¹ by rw [_root_.mul_inv_rev, inv_inv], hd.2.1]
    ring
  obtain ⟨S, hS⟩ : ∃ S, ∑ a, c a = S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, ∑ a, c a * d a = T := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : G → ℝ, ∀ a, e a = if a = 1 then 1 else 0 := ⟨_, fun a => rfl⟩
  have he1 : ∑ a, e a = 1 := by
    rw [sum_eq_single (1 : G) (fun b _ hb => by rw [he, ite_eq_right hb])
      (fun h => absurd (mem_univ _) h), he, ite_eq_left rfl]
  have h1 : ∑ a, ∑ b, c a * (Matrix.of fun a b : G => (d a + d b - d (a⁻¹ * b)) / 2) a b * c b =
      ((∑ a, c a * d a) * (∑ b, c b) + (∑ a, c a) * (∑ b, c b * d b) -
        ∑ a, ∑ b, c a * c b * d (a⁻¹ * b)) / 2 := by
    rw [sum_mul_sum, sum_mul_sum]
    simp only [of_apply, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ b, (c a - S * e a) * (c b - S * e b) * d (a⁻¹ * b) =
      ∑ a, ∑ b, c a * c b * d (a⁻¹ * b) - S * (∑ a, ∑ b, e a * c b * d (a⁻¹ * b)) -
        S * (∑ a, ∑ b, c a * e b * d (a⁻¹ * b)) +
        S ^ 2 * (∑ a, ∑ b, e a * e b * d (a⁻¹ * b)) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h3 : ∑ a, ∑ b, e a * c b * d (a⁻¹ * b) = T := by
    rw [sum_eq_single (1 : G)]
    · simp [he, hT]
    · intro a _ ha
      simp [he, ha]
    · intro h
      exact absurd (mem_univ _) h
  have h4 : ∀ a, ∑ b, c a * e b * d (a⁻¹ * b) = c a * d a := by
    intro a
    rw [sum_eq_single (1 : G)]
    · simp [he, hd.2.1]
    · intro b _ hb
      simp [he, hb]
    · intro h
      exact absurd (mem_univ _) h
  have h5 : ∑ a, ∑ b, e a * e b * d (a⁻¹ * b) = 0 :=
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => by
      rw [he, he]
      split_ifs with ha hb hb <;> simp [ha, hb, hd.1]
  have hA : ∑ a, ∑ b, (c a - S * e a) * (c b - S * e b) * d (a⁻¹ * b) ≤ 0 :=
    sum_mul_negativeType_nonpos hd (fun a => c a - S * e a)
      (by simp only [sum_sub_distrib, ← mul_sum, he1, hS]; ring)
  rw [h2, h3, sum_congr rfl fun a _ => h4 a, hT, h5] at hA
  rw [h1, hT, hS]
  linarith

noncomputable def productRegularIsometry {G : Type*} [Group G] [Fintype G] (g : G) :
    EuclideanSpace ℂ (G × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (G × G) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (Equiv.mulRight g).symm (Equiv.refl G))

theorem productRegularIsometry_apply {G : Type*} [Group G] [Fintype G] (g : G)
    (f : EuclideanSpace ℂ (G × G)) (p : G × G) :
    productRegularIsometry g f p = f (p.1 * g, p.2) := rfl

noncomputable def productRegularRepresentation (G : Type*) [Group G] [Fintype G] :
    G →* (EuclideanSpace ℂ (G × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (G × G)) where
  toFun := productRegularIsometry
  map_one' := by
    ext f p
    exact (productRegularIsometry_apply 1 f p).trans (congrArg f (Prod.ext (mul_one _) rfl))
  map_mul' g h := by
    ext f p
    exact (productRegularIsometry_apply (g * h) f p).trans
      (congrArg f (Prod.ext (mul_assoc _ _ _).symm rfl))

theorem exists_representation_of_isNegativeType {G : Type} [Group G] [Fintype G] {d : G → ℝ}
    (hd : IsNegativeType d) :
    ∃ (π : G →* EuclideanSpace ℂ (G × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (G × G))
      (u : EuclideanSpace ℂ (G × G)), ∀ g, d g = ‖π g u - u‖ ^ 2 := by
  classical
  have hK := posSemidef_centeredKernel hd
  have hH := hK.1
  have hlam : ∀ k, 0 ≤ hH.eigenvalues k := hK.eigenvalues_nonneg
  have hentry : ∀ a b : G, (Matrix.of fun a b : G => (d a + d b - d (a⁻¹ * b)) / 2) a b =
      ∑ k, hH.eigenvectorBasis k a * hH.eigenvalues k * hH.eigenvectorBasis k b := by
    intro a b
    have hs := congrFun (congrFun hH.spectral_theorem a) b
    rw [hs, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp [Matrix.mul_diagonal, Matrix.star_apply]
  obtain ⟨B, hB⟩ : ∃ B : G → G → ℝ, ∀ x k,
      B x k = Real.sqrt (hH.eigenvalues k) * hH.eigenvectorBasis k x := ⟨_, fun _ _ => rfl⟩
  have hBd : ∀ x y : G, ∑ k, (B x k - B y k) ^ 2 = d (x⁻¹ * y) := by
    intro x y
    have e1 : ∀ k, (B x k - B y k) ^ 2 =
        hH.eigenvectorBasis k x * hH.eigenvalues k * hH.eigenvectorBasis k x +
          hH.eigenvectorBasis k y * hH.eigenvalues k * hH.eigenvectorBasis k y -
          2 * (hH.eigenvectorBasis k x * hH.eigenvalues k * hH.eigenvectorBasis k y) := by
      intro k
      rw [hB, hB, ← mul_sub, mul_pow, Real.sq_sqrt (hlam k)]
      ring
    rw [sum_congr rfl fun k _ => e1 k, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← hentry, ← hentry, ← hentry]
    simp only [of_apply, inv_mul_cancel, hd.1]
    ring
  have hN0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hN1 : (Fintype.card G : ℝ) ≠ 0 := hN0.ne'
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℂ (G × G),
      ∀ p : G × G, u p = ((B p.1 p.2 / Real.sqrt (Fintype.card G) : ℝ) : ℂ) :=
    ⟨WithLp.toLp 2 fun p => ((B p.1 p.2 / Real.sqrt (Fintype.card G) : ℝ) : ℂ), fun _ => rfl⟩
  refine ⟨productRegularRepresentation G, u, fun g => ?_⟩
  have hp : ∀ p : G × G, ‖(productRegularRepresentation G g u - u) p‖ ^ 2 =
      (B (p.1 * g) p.2 - B p.1 p.2) ^ 2 / Fintype.card G := by
    intro p
    rw [PiLp.sub_apply, show productRegularRepresentation G g u p = u (p.1 * g, p.2) from rfl,
      hu, hu, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← sub_div,
      div_pow, Real.sq_sqrt hN0.le]
  have hinv : ∀ x : G, (x * g)⁻¹ * x = g⁻¹ := fun x => by
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [EuclideanSpace.norm_sq_eq, sum_congr rfl fun p _ => hp p, Fintype.sum_prod_type]
  simp only [← sum_div, hBd, hinv, hd.2.1, sum_const, card_univ, nsmul_eq_mul]
  exact (mul_div_cancel_left₀ (d g) hN1).symm

end P0035
