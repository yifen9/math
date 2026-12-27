module

public import B0139

@[expose] public section

namespace P0048

open Module Finset Matrix LinearMap B0139
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {N h : ℕ}

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_spectralScaling_le' (ψ : OrthonormalBasis (Fin N) ℂ V)
    (ν : Fin N → ℝ) {w : ℕ} (o : Fin w → V) (ho : Orthonormal ℂ o) (hw : 1 ≤ w) {s : ℝ}
    (hlev : ∑ k, ν k * ∑ a, ‖inner ℂ (ψ k) (o a)‖ ^ 2 = s) (hsq : ∑ k, ν k ^ 2 = s)
    (hs : s ≤ w) :
    gramDeterminant (fun a => spectralScaling ψ
      (fun k => (Real.exp (-(ν k) / (4 * w)) : ℂ)) (o a)) ≤ 1 - s / (4 * w) := by
  set t : ℝ := 1 / (4 * w) with ht
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have htpos : 0 < t := by positivity
  have hs0 : 0 ≤ s := hsq ▸ Finset.sum_nonneg fun k _ => sq_nonneg (ν k)
  set M := coordinateMatrix ψ o
  have hG : gramDeterminant (fun a => spectralScaling ψ
      (fun k => (Real.exp (-(ν k) / (4 * w)) : ℂ)) (o a)) =
      ∑ T, (∏ k ∈ T, Real.exp (-(ν k) / (4 * w)) ^ 2) * minorWeight M T := by
    rw [gramDeterminant_eq_weightedMinorSum (fun k => ψ k)
      (fun k => ‖(Real.exp (-(ν k) / (4 * w)) : ℂ)‖ ^ 2) _ o
      (fun a b => inner_spectralScaling_spectralScaling ψ _ (o a) (o b)), weightedMinorSum_eq]
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h4tw : 4 * t * w ≤ 1 := by
    have hw0 : (w : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < w).ne'
    have e : 4 * t * w = 1 := by
      rw [ht]
      field_simp
    exact e.le
  have h4t2 : 4 * t ^ 2 * (w * s) ≤ 1 := by
    have e1 : 4 * t ^ 2 * (w * s) ≤ 4 * t ^ 2 * (w * w) := by
      have : 0 ≤ 4 * t ^ 2 * w := by positivity
      nlinarith
    have e2 : 4 * t ^ 2 * (w * w) = (4 * t * w) * (t * w) := by ring
    have e3 : t * w ≤ 1 := by nlinarith
    have e4 : 0 ≤ t * w := by positivity
    nlinarith
  have hterm : ∀ T : Finset (Fin N), T.card = w →
      (∏ k ∈ T, Real.exp (-(ν k) / (4 * w)) ^ 2) ≤
        1 - 2 * t * (∑ k ∈ T, ν k) + 4 * t ^ 2 * (w * s) := by
    intro T hT
    have hprod : (∏ k ∈ T, Real.exp (-(ν k) / (4 * w)) ^ 2) =
        Real.exp (-(2 * t * ∑ k ∈ T, ν k)) := by
      have e : ∀ k ∈ T, Real.exp (-(ν k) / (4 * w)) ^ 2 = Real.exp (-(2 * t * ν k)) := by
        intro k _
        rw [sq, ← Real.exp_add, ht]
        congr 1
        ring
      rw [Finset.prod_congr rfl e, ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hsqT : (∑ k ∈ T, ν k) ^ 2 ≤ w * s := by
      have h1 : (∑ k ∈ T, ν k) ^ 2 ≤ T.card * ∑ k ∈ T, ν k ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) ν
        simpa using this
      have h2 : ∑ k ∈ T, ν k ^ 2 ≤ s := by
        rw [← hsq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          fun k _ _ => sq_nonneg (ν k)
      rw [hT] at h1
      have : (w : ℝ) * ∑ k ∈ T, ν k ^ 2 ≤ w * s := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hx2 : (-(2 * t * ∑ k ∈ T, ν k)) ^ 2 ≤ 4 * t ^ 2 * (w * s) := by
      have : (-(2 * t * ∑ k ∈ T, ν k)) ^ 2 = 4 * t ^ 2 * (∑ k ∈ T, ν k) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsqT (by positivity)
    have hx : |-(2 * t * ∑ k ∈ T, ν k)| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith
    rw [hprod]
    have := exp_le_one_add_add_sq hx
    linarith
  have hterm' : ∀ T : Finset (Fin N),
      (∏ k ∈ T, Real.exp (-(ν k) / (4 * w)) ^ 2) * minorWeight M T ≤
        (1 - 2 * t * (∑ k ∈ T, ν k) + 4 * t ^ 2 * (w * s)) * minorWeight M T := by
    intro T
    by_cases hT : T.card = w
    · exact mul_le_mul_of_nonneg_right (hterm T hT) (minorWeight_nonneg M T)
    · have : minorWeight M T = 0 := by
        unfold minorWeight
        rw [dite_eq_right hT]
      rw [this, mul_zero, mul_zero]
  rw [hG]
  refine (Finset.sum_le_sum fun T _ => hterm' T).trans ?_
  have hsum1 := sum_minorWeight_of_orthonormal ψ ho
  have hsum2 := sum_minorWeight_mul_sum ψ ho ν
  rw [hlev] at hsum2
  have e : ∑ T, (1 - 2 * t * (∑ k ∈ T, ν k) + 4 * t ^ 2 * (w * s)) * minorWeight M T =
      (1 + 4 * t ^ 2 * (w * s)) * ∑ T, minorWeight M T -
        2 * t * ∑ T, (∑ k ∈ T, ν k) * minorWeight M T := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    ring
  rw [e, hsum1, hsum2]
  have hst : s / (4 * w) = t * s := by
    rw [ht]
    ring
  rw [hst]
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 h4tw) htpos.le) hs0
  nlinarith

theorem exists_descent' (U : Fin h → V ≃ₗᵢ[ℂ] V) {S : V →ₗ[ℂ] V} (hS : S.IsSymmetric)
    (hSc : IsCommuting U S) (K : Submodule ℂ V) (hK : 1 ≤ finrank ℂ K)
    (htr : hilbertSchmidtInner LinearMap.id S = 0)
    (hSP : hilbertSchmidtInner S (projectionOnto K) = (hilbertSchmidtNormSq S : ℂ))
    (hsw : hilbertSchmidtNormSq S ≤ finrank ℂ K) :
    ∃ E : V ≃ₗ[ℂ] V, (∀ j v, U j (E v) = E (U j v)) ∧
      (∀ u : Fin (finrank ℂ V) → V, gramDeterminant (fun i => E (u i)) = gramDeterminant u) ∧
      ∀ c : Fin (finrank ℂ K) → V, (∀ a, c a ∈ K) →
        gramDeterminant (fun a => E (c a)) ≤
          (1 - hilbertSchmidtNormSq S / (4 * (finrank ℂ K : ℝ))) * gramDeterminant c := by
  set ψ := hS.eigenvectorBasis rfl
  set ν := hS.eigenvalues rfl
  have hψ : ∀ i, S (ψ i) = (ν i : ℂ) • ψ i := fun i => hS.apply_eigenvectorBasis rfl i
  set cf : Fin (finrank ℂ V) → ℂ :=
    fun k => (Real.exp (-(ν k) / (4 * (finrank ℂ K : ℝ))) : ℂ)
  have hcf : ∀ k, cf k ≠ 0 := fun k => Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  refine ⟨spectralScalingEquiv ψ cf hcf, fun j v => ?_, fun u => ?_, fun c hc => ?_⟩
  · rw [spectralScalingEquiv_apply, spectralScalingEquiv_apply]
    exact spectralScaling_commute (A := (U j).toLinearEquiv.toLinearMap) hS
      (fun v => (hSc j v).symm) ψ ν hψ cf (fun i k hik => by simp only [cf, hik]) v
  · have htr' : ∑ k, ν k = 0 := by
      have := sum_eigenvalues_eq hS
      rw [htr] at this
      exact_mod_cast this
    have hprod : ∏ k, ‖cf k‖ ^ 2 = 1 := by
      have e : ∀ k, ‖cf k‖ ^ 2 = Real.exp ((-2 / (4 * (finrank ℂ K : ℝ))) * ν k) := by
        intro k
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq,
          ← Real.exp_add]
        congr 1
        ring
      simp_rw [e]
      rw [← Real.exp_sum, ← Finset.mul_sum, htr', mul_zero, Real.exp_zero]
    simp only [spectralScalingEquiv_apply]
    rw [gramDeterminant_eq_prod_mul (fun k => ψ k) (fun k => ‖cf k‖ ^ 2) _ u
        (fun a b => inner_spectralScaling_spectralScaling ψ cf (u a) (u b)),
      gramDeterminant_eq_prod_mul (fun k => ψ k) (fun _ => 1) u u
        (fun a b => inner_eq_sum_orthonormalBasis ψ (u a) (u b)), hprod]
    simp
  · set o := stdOrthonormalBasis ℂ K
    set A : Matrix (Fin (finrank ℂ K)) (Fin (finrank ℂ K)) ℂ :=
      Matrix.of fun b a => inner ℂ ((o b : K) : V) (c a)
    have hcexp : ∀ a, c a = ∑ b, A b a • ((o b : K) : V) := by
      intro a
      have h1 := o.sum_repr' (⟨c a, hc a⟩ : K)
      have h2 : ((∑ b, inner ℂ (o b) (⟨c a, hc a⟩ : K) • o b : K) : V) = c a := by rw [h1]
      rw [Submodule.coe_sum] at h2
      simp only [Submodule.coe_smul, Submodule.coe_inner] at h2
      rw [← h2]
      rfl
    have hEc : (fun a => spectralScalingEquiv ψ cf hcf (c a)) =
        fun a => ∑ b, A b a • spectralScaling ψ cf ((o b : K) : V) := by
      funext a
      rw [spectralScalingEquiv_apply, hcexp a, map_sum]
      simp only [map_smul]
    have hc' : c = fun a => ∑ b, A b a • ((o b : K) : V) := funext hcexp
    have ho : Orthonormal ℂ (fun b => ((o b : K) : V)) :=
      o.orthonormal.comp_linearIsometry K.subtypeₗᵢ
    have hlev : ∑ k, ν k * ∑ b, ‖inner ℂ (ψ k) ((o b : K) : V)‖ ^ 2 =
        hilbertSchmidtNormSq S := by
      have := sum_eigenvalues_mul_eq hS K
      rw [hSP] at this
      exact_mod_cast this
    have hle := gramDeterminant_spectralScaling_le' ψ ν (fun b => ((o b : K) : V)) ho hK hlev
      (sum_sq_eigenvalues_eq hS) hsw
    rw [hEc, gramDeterminant_combination]
    conv_rhs => rw [hc', gramDeterminant_combination, gramDeterminant_orthonormal ho]
    have hA : 0 ≤ ‖A.det‖ ^ 2 := by positivity
    calc ‖A.det‖ ^ 2 * gramDeterminant (fun b => spectralScaling ψ cf ((o b : K) : V))
        ≤ ‖A.det‖ ^ 2 * (1 - hilbertSchmidtNormSq S / (4 * (finrank ℂ K : ℝ))) :=
          mul_le_mul_of_nonneg_left hle hA
      _ = (1 - hilbertSchmidtNormSq S / (4 * (finrank ℂ K : ℝ))) * (‖A.det‖ ^ 2 * 1) := by
          ring

end P0048
