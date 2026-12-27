module

public import P0047.Theorems

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology B0142
open scoped ENNReal NNReal RealInnerProductSpace

section

variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)}

theorem sum_integral_sq_posteriorMean_le_pi (hX : Measurable X)
    {V : Ω → EuclideanSpace ℝ (Fin (k + 1))} (hV : Measurable V) (hV1 : ∀ ω, ‖V ω‖ = 1)
    {ψ : ℝ → ℝ} (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (marginalDensity P X y))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∑ j : Fin k, ∫ y, (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      1792 * π * ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hc2 : (∫ t, |t| ∂gaussianReal 0 1) ^ 2 = 2 / π := sq_integral_abs_gaussianReal
  have hc0 : 0 < (∫ t, |t| ∂gaussianReal 0 1) ^ 2 := by rw [hc2]; positivity
  have hJ0 : 0 ≤ ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    refine integral_nonneg fun y ↦ ?_
    have hs := marginalDensity_pos (P := P) hX y
    show 0 ≤ ψ (marginalDensity P X y)
    rcases le_total (marginalDensity P X y) 2 with h | h
    · have h1 := hψ1 _ hs h
      nlinarith [sq_nonneg (marginalDensity P X y - 1)]
    · have h1 := hψ2 _ h
      linarith
  have hGm := measurable_integral_sign_mul_affineResidualDensity (P := P) hX hV
  have hG2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1)) ↦
      (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, p.2⟫ - 1) *
        affineResidualDensity P X p.1 ω ∂P) ^ 2)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (k + 1))))) := by
    refine ((integrable_two_add_norm_sq.const_mul 4).mul_prod (integrable_const (1 : ℝ))).mono'
      (hGm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_one]
    exact sq_integral_sign_mul_affineResidualDensity_le (P := P) hX hV p.1 p.2
  have hj2 : ∀ j : Fin k, Integrable (fun y ↦
      (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun j ↦
    integrable_sq_sub_affineProjection
      (measurable_posteriorMean (P := P) hX
        ((EuclideanSpace.proj (Fin.castSucc j)).continuous.measurable.comp hV))
      (abs_posteriorMean_le (P := P) hX fun ω ↦ abs_apply_le_one (hV1 ω) _)
  have hy : ∀ y, ∑ j : Fin k, (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
      affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2 ≤
      ((∫ t, |t| ∂gaussianReal 0 1) ^ 2)⁻¹ *
        ∫ ξ, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
          affineResidualDensity P X y ω ∂P) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) := by
    intro y
    rw [le_inv_mul_iff₀ hc0]
    exact sum_sq_posteriorMean_sub_affineProjection_le (P := P) hX hV hV1 y
  have hξ := integral_sq_integral_sign_mul_le (P := P) hX hV hψ1 hψ2 hψi
  calc ∑ j : Fin k, ∫ y, (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      = ∫ y, ∑ j : Fin k, (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        (integral_finsetSum _ fun j _ ↦ hj2 j).symm
    _ ≤ ∫ y, ((∫ t, |t| ∂gaussianReal 0 1) ^ 2)⁻¹ *
          ∫ ξ, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
            affineResidualDensity P X y ω ∂P) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        integral_mono (integrable_finsetSum _ fun j _ ↦ hj2 j)
          (hG2.integral_prod_left.const_mul _) hy
    _ = ((∫ t, |t| ∂gaussianReal 0 1) ^ 2)⁻¹ *
          ∫ ξ, ∫ y, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
            affineResidualDensity P X y ω ∂P) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))
          ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) := by
        rw [integral_const_mul, integral_integral_swap hG2]
    _ ≤ ((∫ t, |t| ∂gaussianReal 0 1) ^ 2)⁻¹ *
          ∫ ξ, 4 * (896 * ∫ y, ψ (marginalDensity P X y)
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)))
          ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) :=
        mul_le_mul_of_nonneg_left (integral_mono hG2.integral_prod_right
          (integrable_const _) hξ) (inv_nonneg.2 hc0.le)
    _ = 1792 * π * ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [integral_const, probReal_univ, one_smul, hc2, inv_div]
        ring

end

set_option maxHeartbeats 1000000 in
theorem near_affine_of_divergence_pi {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X G : Ω → EuclideanSpace ℝ (Fin d)} {V : Ω → H} (hX : Measurable X) (hG : Measurable G)
    (hV : StronglyMeasurable V) (hV1 : ∀ ω, ‖V ω‖ ≤ 1)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (X ω, V ω)) P) :
    ∃ L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] H, ∀ ψ : ℝ → ℝ,
      (∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) → (∀ s, 2 ≤ s → s / 8 ≤ ψ s) →
      Integrable (fun y ↦ ψ (marginalDensity P X y)) (stdGaussian (EuclideanSpace ℝ (Fin d))) →
      ∫ ω, ‖radialRetraction (L ((X + G) ω)) -
        P[V | MeasurableSpace.comap (X + G) inferInstance] ω‖ ^ 2 ∂P ≤
        (3584 * π + 32) *
          ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  have hSm : Measurable (marginalDensity P X) := measurable_marginalDensity hX
  have hSpos : ∀ y, 0 < marginalDensity P X y := marginalDensity_pos hX
  have hVm : Measurable V := hV.measurable
  have hT : Measurable fun ω ↦ (X ω, V ω) := hX.prodMk hVm
  have hYm : Measurable (X + G) := hX.add hG
  have hm : MeasurableSpace.comap (X + G) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hYm.comap_le
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable 1 (ae_of_all _ hV1)
  have hr := measurable_posteriorDensity (P := P) hX
  set m : EuclideanSpace ℝ (Fin d) → H := fun y ↦ ∫ ω, posteriorDensity P X ω y • V ω ∂P
    with hmdef
  have hmi : ∀ y, Integrable (fun ω ↦ posteriorDensity P X ω y • V ω) P := fun y ↦
    (integrable_posteriorDensity hX y).mono'
      ((hr.comp measurable_prodMk_left).aestronglyMeasurable.smul hV.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg (posteriorDensity_pos hX ω y).le]
        exact mul_le_of_le_one_right (posteriorDensity_pos hX ω y).le (hV1 ω))
  have hmm : StronglyMeasurable m := by
    have h : StronglyMeasurable fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
        posteriorDensity P X p.2 p.1 • V p.2 :=
      hr.stronglyMeasurable.smul (hV.comp_measurable measurable_snd)
    exact h.integral_prod_right'
  have hm1 : ∀ y, ‖m y‖ ≤ 1 := fun y ↦ by
    refine (norm_integral_le_of_norm_le (integrable_posteriorDensity hX y)
      (ae_of_all _ fun ω ↦ ?_)).trans_eq (integral_posteriorDensity hX y)
    rw [norm_smul, Real.norm_of_nonneg (posteriorDensity_pos hX ω y).le]
    exact mul_le_of_le_one_right (posteriorDensity_pos hX ω y).le (hV1 ω)
  have hmint : Integrable m γ := Integrable.of_bound hmm.aestronglyMeasurable 1 (ae_of_all _ hm1)
  have hlin : ∀ y, Integrable (fun x ↦ ⟪x, y⟫ • m x) γ := fun y ↦ by
    refine (integrable_inner_stdGaussian y).norm.mono'
      ((continuous_id.inner continuous_const).measurable.aestronglyMeasurable.smul
        hmm.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, real_inner_comm]
    exact mul_le_of_le_one_right (norm_nonneg _) (hm1 x)
  let lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] H :=
    { toFun := fun y ↦ ∫ x, ⟪x, y⟫ • m x ∂γ
      map_add' := fun y y' ↦ by
        simp only [inner_add_right, add_smul]
        exact integral_add (hlin y) (hlin y')
      map_smul' := fun c y ↦ by
        simp only [real_inner_smul_right, mul_smul, RingHom.id_apply]
        exact integral_smul c _ }
  set a : H := ∫ y, m y ∂γ with ha
  let L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] H :=
    { toFun := fun y ↦ a + lin y
      linear := lin
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, map_add]
        abel }
  refine ⟨L, fun ψ hψ1 hψ2 hψi ↦ ?_⟩
  set J := ∫ y, ψ (marginalDensity P X y) ∂γ with hJ
  have hψ0 : ∀ y, 0 ≤ ψ (marginalDensity P X y) := fun y ↦
    nonneg_of_divergence_bounds hψ1 hψ2 (hSpos y)
  have hJ0 : 0 ≤ J := integral_nonneg hψ0
  have hLe : ∀ e : H, ‖e‖ ≤ 1 → ∀ y, ⟪e, L y⟫ =
      affineProjection (posteriorMean P X fun ω ↦ ⟪e, V ω⟫) y := by
    intro e he y
    have hw : Measurable fun ω ↦ ⟪e, V ω⟫ :=
      (continuous_const.inner continuous_id).measurable.comp hVm
    have hw1 : ∀ ω, |⟪e, V ω⟫| ≤ 1 := fun ω ↦ (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg e, norm_nonneg (V ω), hV1 ω])
    have hme : ∀ x, ⟪e, m x⟫ = posteriorMean P X (fun ω ↦ ⟪e, V ω⟫) x := by
      intro x
      show ⟪e, ∫ ω, posteriorDensity P X ω x • V ω ∂P⟫ = _
      rw [posteriorMean_eq_integral, ← integral_inner (hmi x) e]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only
      rw [real_inner_smul_right, mul_comm]
    show ⟪e, a + ∫ x, ⟪x, y⟫ • m x ∂γ⟫ = _
    unfold affineProjection
    rw [inner_add_right, ha, ← integral_inner hmint e, ← integral_inner (hlin y) e]
    simp_rw [real_inner_smul_right, hme]
    rw [real_inner_comm y, ← integral_mul_inner_eq (measurable_posteriorMean hX hw)
      (abs_posteriorMean_le hX hw1) y]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [real_inner_comm]
  set Z := P[V | MeasurableSpace.comap (X + G) inferInstance] with hZ
  have hZm : StronglyMeasurable Z := stronglyMeasurable_condExp.mono hm
  have hZ1 : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ hV1)
  have hZe : ∀ e : H, ‖e‖ ≤ 1 → (fun ω ↦ ⟪e, Z ω⟫) =ᵐ[P]
      fun ω ↦ posteriorMean P X (fun ω ↦ ⟪e, V ω⟫) ((X + G) ω) := by
    intro e he
    set w : EuclideanSpace ℝ (Fin d) × H → ℝ := fun τ ↦ max (-1) (min 1 ⟪e, τ.2⟫) with hwdef
    have hwm : Measurable w := measurable_const.max (measurable_const.min
      ((continuous_const.inner continuous_id).measurable.comp measurable_snd))
    have hwb : ∀ τ, |w τ| ≤ 1 := by
      intro τ
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hwT : (fun ω ↦ w (X ω, V ω)) = fun ω ↦ ⟪e, V ω⟫ := by
      funext ω
      have h1 : |⟪e, V ω⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg e, norm_nonneg (V ω), hV1 ω])
      rw [abs_le] at h1
      simp only [hwdef]
      rw [min_eq_right h1.2, max_eq_right h1.1]
    have h := condExp_eq_likelihood_div (T := fun ω ↦ (X ω, V ω)) (χ := Prod.fst) hT hG
      measurable_fst hGlaw hind hwm hwb
    rw [hwT] at h
    have hcomm := (innerSL ℝ e).comp_condExp_comm
      (m := MeasurableSpace.comap (X + G) inferInstance) hVi
    have hc1 : (⇑(innerSL ℝ e) ∘ V) = fun ω ↦ ⟪e, V ω⟫ := by
      funext ω
      simp
    rw [hc1] at hcomm
    filter_upwards [hcomm, h] with ω h1 h2
    simp only [Function.comp_apply, innerSL_apply_apply] at h1
    exact h1.trans h2
  have hcov : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g →
      ∫ ω, g ((X + G) ω) ∂P = ∫ y, marginalDensity P X y * g y ∂γ := by
    intro g hg
    have hmap : P.map (X + G) = γ.withDensity fun y ↦ ENNReal.ofReal (marginalDensity P X y) :=
      map_add_eq_withDensity (T := fun ω ↦ (X ω, V ω)) (χ := Prod.fst) hT hG measurable_fst
        hGlaw hind
    rw [← integral_map hYm.aemeasurable hg.aestronglyMeasurable, hmap,
      integral_withDensity_ofReal hSm fun y ↦ (hSpos y).le]
  set c : Ω → ℝ := fun ω ↦ if marginalDensity P X ((X + G) ω) ≤ 2 then 1 else 0 with hcdef
  have hcm : Measurable c :=
    Measurable.ite (measurableSet_le (hSm.comp hYm) measurable_const) measurable_const
      measurable_const
  have hLc : Continuous L := AffineMap.continuous_of_finiteDimensional L
  have hLY : StronglyMeasurable fun ω ↦ L ((X + G) ω) :=
    hLc.comp_stronglyMeasurable hYm.stronglyMeasurable
  set U : Ω → H := fun ω ↦ c ω • (L ((X + G) ω) - Z ω) with hUdef
  have hUm : StronglyMeasurable U := hcm.stronglyMeasurable.smul (hLY.sub hZm)
  have hcoord : ∀ e : H, ‖e‖ ≤ 1 → ∫ ω, ⟪e, U ω⟫ ^ 2 ∂P ≤
      2 * ∫ y, (posteriorMean P X (fun ω ↦ ⟪e, V ω⟫) y -
        affineProjection (posteriorMean P X fun ω ↦ ⟪e, V ω⟫) y) ^ 2 ∂γ := by
    intro e he
    have hw : Measurable fun ω ↦ ⟪e, V ω⟫ :=
      (continuous_const.inner continuous_id).measurable.comp hVm
    have hw1 : ∀ ω, |⟪e, V ω⟫| ≤ 1 := fun ω ↦ (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg e, norm_nonneg (V ω), hV1 ω])
    have hqm : Measurable (posteriorMean P X fun ω ↦ ⟪e, V ω⟫) := measurable_posteriorMean hX hw
    have hgm : Measurable fun y ↦ (if marginalDensity P X y ≤ 2 then (1 : ℝ) else 0) *
        (posteriorMean P X (fun ω ↦ ⟪e, V ω⟫) y -
          affineProjection (posteriorMean P X fun ω ↦ ⟪e, V ω⟫) y) ^ 2 :=
      (Measurable.ite (measurableSet_le hSm measurable_const) measurable_const
        measurable_const).mul ((hqm.sub (measurable_affineProjection _)).pow_const 2)
    have hae : (fun ω ↦ ⟪e, U ω⟫ ^ 2) =ᵐ[P] fun ω ↦
        (if marginalDensity P X ((X + G) ω) ≤ 2 then (1 : ℝ) else 0) *
          (posteriorMean P X (fun ω ↦ ⟪e, V ω⟫) ((X + G) ω) -
            affineProjection (posteriorMean P X fun ω ↦ ⟪e, V ω⟫) ((X + G) ω)) ^ 2 := by
      filter_upwards [hZe e he] with ω hω
      simp only [hUdef, hcdef]
      rw [real_inner_smul_right, inner_sub_right, hLe e he, hω]
      split_ifs <;> ring
    rw [integral_congr_ae hae, hcov _ hgm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ ?_)
      ((integrable_sq_sub_affineProjection hqm (abs_posteriorMean_le hX hw1)).const_mul 2)
      (ae_of_all _ fun y ↦ ?_)
    · simp only
      exact mul_nonneg (hSpos y).le (mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _))
    · simp only
      split_ifs with h2
      · nlinarith [sq_nonneg (posteriorMean P X (fun ω ↦ ⟪e, V ω⟫) y -
          affineProjection (posteriorMean P X fun ω ↦ ⟪e, V ω⟫) y), hSpos y]
      · simp only [zero_mul, mul_zero]
        positivity
  have hB : ∫ ω, ‖U ω‖ ^ 2 ∂P ≤ 2 * (1792 * π * J) := by
    refine integral_norm_sq_le_of_orthonormal hUm fun k e he ↦ ?_
    have hW := sum_integral_sq_posteriorMean_le_pi (P := P) hX
      (V := fun ω ↦ extendedCoordinates e (V ω))
      ((continuous_extendedCoordinates e).measurable.comp hVm)
      (fun ω ↦ norm_extendedCoordinates he (hV1 ω)) hψ1 hψ2 hψi
    simp only [extendedCoordinates_castSucc] at hW
    calc ∑ j, ∫ ω, ⟪e j, U ω⟫ ^ 2 ∂P ≤ ∑ j, 2 * ∫ y,
        (posteriorMean P X (fun ω ↦ ⟪e j, V ω⟫) y -
          affineProjection (posteriorMean P X fun ω ↦ ⟪e j, V ω⟫) y) ^ 2 ∂γ :=
          Finset.sum_le_sum fun j _ ↦ hcoord (e j) (he.1 j).le
      _ = 2 * ∑ j, ∫ y, (posteriorMean P X (fun ω ↦ ⟪e j, V ω⟫) y -
          affineProjection (posteriorMean P X fun ω ↦ ⟪e j, V ω⟫) y) ^ 2 ∂γ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (1792 * π * J) := mul_le_mul_of_nonneg_left hW (by norm_num)
  have hlarge : ∫ ω, (if marginalDensity P X ((X + G) ω) ≤ 2 then (0 : ℝ) else 4) ∂P ≤
      32 * J := by
    have hkm : Measurable fun y ↦ if marginalDensity P X y ≤ 2 then (0 : ℝ) else 4 :=
      Measurable.ite (measurableSet_le hSm measurable_const) measurable_const measurable_const
    rw [hcov _ hkm, hJ, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ ?_) (hψi.const_mul 32)
      (ae_of_all _ fun y ↦ ?_)
    · simp only
      split_ifs
      · simp
      · exact mul_nonneg (hSpos y).le (by norm_num)
    · simp only
      split_ifs with h2
      · rw [mul_zero]
        exact mul_nonneg (by norm_num) (hψ0 y)
      · have := hψ2 _ (not_le.1 h2).le
        linarith
  set C := ‖LinearMap.toContinuousLinearMap lin‖ with hCdef
  have hC0 : 0 ≤ C := norm_nonneg _
  have hLb : ∀ y, ‖L y‖ ≤ ‖a‖ + C * ‖y‖ := fun y ↦ by
    have h1 := (LinearMap.toContinuousLinearMap lin).le_opNorm y
    simp only [LinearMap.coe_toContinuousLinearMap'] at h1
    have h2 : ‖a + lin y‖ ≤ ‖a‖ + ‖lin y‖ := norm_add_le _ _
    show ‖a + lin y‖ ≤ _
    linarith
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (if marginalDensity P X y ≤ 2 then 1 else 0) * (2 * (‖a‖ + C * ‖y‖) ^ 2 + 2) with hkdef
  have hkm : Measurable k :=
    (Measurable.ite (measurableSet_le hSm measurable_const) measurable_const
      measurable_const).mul ((((measurable_const.add (measurable_const.mul
        measurable_norm)).pow_const 2).const_mul 2).add measurable_const)
  have hkY : Integrable (fun ω ↦ k ((X + G) ω)) P := by
    have hmap : P.map (X + G) = γ.withDensity fun y ↦ ENNReal.ofReal (marginalDensity P X y) :=
      map_add_eq_withDensity (T := fun ω ↦ (X ω, V ω)) (χ := Prod.fst) hT hG measurable_fst
        hGlaw hind
    have h1 : Integrable k (P.map (X + G)) := by
      rw [hmap, integrable_withDensity_iff_integrable_smul' hSm.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (((integrable_two_add_norm_sq (d := d)).const_mul (4 * (‖a‖ + C) ^ 2)).add
        (integrable_const (4 : ℝ))).mono'
        (hSm.ennreal_ofReal.ennreal_toReal.smul hkm).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [ENNReal.toReal_ofReal (hSpos y).le, smul_eq_mul, Real.norm_eq_abs]
      simp only [hkdef, Pi.add_apply]
      have hb1 : ‖a‖ + C * ‖y‖ ≤ (‖a‖ + C) * (2 + ‖y‖) := by
        nlinarith [norm_nonneg a, norm_nonneg y]
      have hb2 : (‖a‖ + C * ‖y‖) ^ 2 ≤ ((‖a‖ + C) * (2 + ‖y‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hb1 2
      rw [mul_pow] at hb2
      split_ifs with h2
      · have hq : 0 ≤ 2 * (‖a‖ + C * ‖y‖) ^ 2 + 2 := by positivity
        have hS2 := mul_le_mul_of_nonneg_right h2 hq
        have hS0 := mul_nonneg (hSpos y).le hq
        rw [abs_le]
        constructor <;> nlinarith
      · rw [zero_mul, mul_zero, abs_zero]
        positivity
    exact (integrable_map_measure hkm.aestronglyMeasurable hYm.aemeasurable).1 h1
  have hUi : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P := by
    refine hkY.mono' (hUm.norm.measurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hZ1] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [hUdef, hcdef, hkdef]
    split_ifs with h2
    · rw [one_smul, one_mul]
      have h3 : ‖L ((X + G) ω) - Z ω‖ ≤ (‖a‖ + C * ‖(X + G) ω‖) + 1 :=
        (norm_sub_le _ _).trans (add_le_add (hLb _) hω)
      have h4 : ‖L ((X + G) ω) - Z ω‖ ^ 2 ≤ ((‖a‖ + C * ‖(X + G) ω‖) + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (‖a‖ + C * ‖(X + G) ω‖ - 1)]
    · rw [zero_smul, norm_zero, zero_mul]
      norm_num
  have hIite : Integrable (fun ω ↦
      if marginalDensity P X ((X + G) ω) ≤ 2 then (0 : ℝ) else 4) P :=
    integrable_of_abs_le_const (Measurable.ite (measurableSet_le (hSm.comp hYm) measurable_const)
      measurable_const measurable_const) (C := 4) fun ω ↦ by
        split_ifs <;> norm_num
  have hpt : ∀ᵐ ω ∂P, ‖radialRetraction (L ((X + G) ω)) - Z ω‖ ^ 2 ≤
      ‖U ω‖ ^ 2 + (if marginalDensity P X ((X + G) ω) ≤ 2 then (0 : ℝ) else 4) := by
    filter_upwards [hZ1] with ω hω
    simp only [hUdef, hcdef]
    split_ifs with h2
    · rw [one_smul, add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_radialRetraction_sub_le hω) 2
    · rw [zero_smul, norm_zero]
      have h3 : ‖radialRetraction (L ((X + G) ω)) - Z ω‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [norm_radialRetraction_le (L ((X + G) ω))])
      nlinarith [norm_nonneg (radialRetraction (L ((X + G) ω)) - Z ω)]
  calc ∫ ω, ‖radialRetraction (L ((X + G) ω)) - Z ω‖ ^ 2 ∂P
      ≤ ∫ ω, (‖U ω‖ ^ 2 +
          (if marginalDensity P X ((X + G) ω) ≤ 2 then (0 : ℝ) else 4)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) (hUi.fun_add hIite) hpt
    _ = ∫ ω, ‖U ω‖ ^ 2 ∂P +
          ∫ ω, (if marginalDensity P X ((X + G) ω) ≤ 2 then (0 : ℝ) else 4) ∂P :=
        integral_add hUi hIite
    _ ≤ 2 * (1792 * π * J) + 32 * J := add_le_add hB hlarge
    _ = (3584 * π + 32) * J := by ring

theorem near_affine_posterior_mean_pi :
    ∀ (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace H] [BorelSpace H] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X G : Ω → EuclideanSpace ℝ (Fin d)) (V : Ω → H),
      Measurable X → Measurable G → StronglyMeasurable V → (∀ ω, ‖V ω‖ ≤ 1) →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (X ω, V ω)) P →
      ∃ L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] H, ∀ J : ℝ, 0 ≤ J →
      (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) = ENNReal.ofReal J ∨
        klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal J) →
        ∫ ω, ‖radialRetraction (L ((X + G) ω)) -
          P[V | MeasurableSpace.comap (X + G) inferInstance] ω‖ ^ 2 ∂P ≤ (3584 * π + 32) * J := by
  intro d H _ _ _ _ _ Ω _ P _ X G V hX hG hV hV1 hGlaw hind
  have hT : Measurable fun ω ↦ (X ω, V ω) := hX.prodMk hV.measurable
  obtain ⟨hk1, hk2⟩ : klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ y, ENNReal.ofReal (klFun (marginalDensity P X y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)) =
      ∫⁻ y, ENNReal.ofReal (marginalDensity P X y - 1 - log (marginalDensity P X y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    klDiv_map_add_eq (T := fun ω ↦ (X ω, V ω)) (χ := Prod.fst) hT hG measurable_fst hGlaw hind
  have hSm : Measurable (marginalDensity P X) := measurable_marginalDensity hX
  have hSpos : ∀ y, 0 < marginalDensity P X y := marginalDensity_pos hX
  obtain ⟨L, hL⟩ := near_affine_of_divergence_pi hX hG hV hV1 hGlaw hind
  refine ⟨L, fun J hJ0 hkl ↦ ?_⟩
  rcases hkl with h | h
  · rw [hk2] at h
    obtain ⟨hi, hJeq⟩ := integrable_of_lintegral_eq
      (f := fun y ↦ marginalDensity P X y - 1 - log (marginalDensity P X y))
      ((hSm.sub_const 1).sub (Real.measurable_log.comp hSm))
      (fun y ↦ nonneg_of_divergence_bounds (ψ := fun s ↦ s - 1 - log s)
        (fun s hs hs2 ↦ sq_sub_one_div_four_le_of_le_two hs hs2)
        (fun s hs ↦ div_eight_le_of_two_le hs) (hSpos y)) hJ0 h
    have hL' := hL (fun s ↦ s - 1 - log s)
      (fun s hs hs2 ↦ sq_sub_one_div_four_le_of_le_two hs hs2)
      (fun s hs ↦ div_eight_le_of_two_le hs) hi
    rwa [hJeq] at hL'
  · rw [hk1] at h
    obtain ⟨hi, hJeq⟩ := integrable_of_lintegral_eq
      (f := fun y ↦ klFun (marginalDensity P X y)) (measurable_klFun.comp hSm)
      (fun y ↦ klFun_nonneg (hSpos y).le) hJ0 h
    have hL' := hL klFun (fun s hs hs2 ↦ sq_sub_one_div_four_le_klFun hs hs2)
      (fun s hs ↦ div_eight_le_klFun hs) hi
    rwa [hJeq] at hL'

theorem affine_bound_le : (3584 * π + 32 : ℝ) < 11292 := by
  have := pi_lt_d4
  linarith

end P0047
