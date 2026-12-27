module

public import P0047.Rare

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped Topology ENNReal RealInnerProductSpace

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Fin 2}
  {G : Ω → EuclideanSpace ℝ (Fin 1)} {p b : ℝ}

theorem rare_recovery_threshold (hB : Measurable B) (hG : Measurable G)
    (hGl : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1))) (hind : IndepFun G B P)
    (hBm : ∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i) (hp0 : 0 < p) (hp1 : p < 1) {c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hk : exp (-((b - c) ^ 2 / 2)) + exp (-(c ^ 2 / 2)) < 1) :
    (p * (1 - p) * (1 - exp (-((b - c) ^ 2 / 2)) - exp (-(c ^ 2 / 2)))) ^ 2 ≤
      (p + exp (-(c ^ 2 / 2))) * varianceCondExp P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0)
        (fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω) := by
  set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he0
  set x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, b • e0] with hx
  set Y : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ x (B ω) + G ω with hY
  set V : Ω → ℝ := fun ω ↦ if B ω = 1 then (1 : ℝ) else 0 with hVdef
  set E1 := exp (-((b - c) ^ 2 / 2)) with hE1
  set E0 := exp (-(c ^ 2 / 2)) with hE0
  have hE0p : 0 < E0 := exp_pos _
  have hne0 : ‖e0‖ = 1 := by rw [he0]; exact norm_single_one
  have hYm : Measurable Y := ((Measurable.of_discrete (f := x)).comp hB).add hG
  have hVm : Measurable V :=
    (Measurable.of_discrete (f := fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)).comp hB
  have hV1 : ∀ ω, |V ω| ≤ 1 := fun ω ↦ by
    simp only [hVdef]
    split_ifs <;> norm_num
  have hmean : ∫ ω, V ω ∂P = p := by
    simp only [hVdef]
    rw [integral_comp_label hB (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0), Fin.sum_univ_two,
      hBm, hBm]
    simp
  set t : EuclideanSpace ℝ (Fin 1) := c • e0 with ht
  set A : Set (EuclideanSpace ℝ (Fin 1)) := {y | c ^ 2 ≤ ⟪t, y⟫} with hAdef
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable
  have hnt : ‖t‖ ^ 2 = c ^ 2 := by
    rw [ht, norm_smul, hne0, mul_one, Real.norm_eq_abs, sq_abs]
  have hinter : ∀ i, P.real (Y ⁻¹' A ∩ B ⁻¹' {i}) =
      ![1 - p, p] i * (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x i + ·) ⁻¹' A) := by
    intro i
    have hSi : MeasurableSet ((x i + ·) ⁻¹' A) := measurable_const_add (x i) hA
    have e : Y ⁻¹' A ∩ B ⁻¹' {i} = G ⁻¹' ((x i + ·) ⁻¹' A) ∩ B ⁻¹' {i} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hY]
      constructor <;> rintro ⟨h1, rfl⟩ <;> exact ⟨h1, rfl⟩
    have hBm' : (P (B ⁻¹' {i})).toReal = ![1 - p, p] i := hBm i
    rw [e]
    simp only [measureReal_def]
    rw [hind.measure_inter_preimage_eq_mul _ _ hSi (measurableSet_singleton i),
      ENNReal.toReal_mul, ← Measure.map_apply hG hSi, hGl, hBm']
    ring
  have hq0 : (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 0 + ·) ⁻¹' A) ≤ E0 := by
    have e : (x 0 + ·) ⁻¹' A = {z | c ^ 2 ≤ ⟪t, z⟫} := by
      ext z
      simp [hx, hAdef]
    rw [e]
    refine (measureReal_le_exp_of_le_inner t (c ^ 2)).trans (le_of_eq ?_)
    rw [hnt, hE0]
    congr 1
    ring
  have hq1 : 1 - E1 ≤ (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 1 + ·) ⁻¹' A) := by
    have hS1 : MeasurableSet ((x 1 + ·) ⁻¹' A) := measurable_const_add (x 1) hA
    set u : EuclideanSpace ℝ (Fin 1) := (-(b - c)) • e0 with hu
    have hnu : ‖u‖ ^ 2 = (b - c) ^ 2 := by
      rw [hu, norm_smul, hne0, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hsub : ((x 1 + ·) ⁻¹' A)ᶜ ⊆ {z | (b - c) ^ 2 ≤ ⟪u, z⟫} := by
      intro z hz
      have hz1 : ¬ (c ^ 2 ≤ ⟪t, x 1 + z⟫) := hz
      have hx1 : x 1 = b • e0 := rfl
      rw [hx1, inner_add_right, ht, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hne0, one_pow, mul_one,
        not_le] at hz1
      show (b - c) ^ 2 ≤ ⟪u, z⟫
      rw [hu, real_inner_smul_left]
      have hw : ⟪e0, z⟫ < c - b := by nlinarith
      nlinarith [mul_pos (sub_pos.2 hcb) (sub_pos.2 hw)]
    have h1 := measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin 1))) hsub
    have h2 := measureReal_le_exp_of_le_inner u ((b - c) ^ 2)
    rw [hnu, show (b - c) ^ 2 / 2 - (b - c) ^ 2 = -((b - c) ^ 2 / 2) by ring, ← hE1] at h2
    rw [probReal_compl_eq_one_sub hS1] at h1
    linarith
  have hq0' : 0 ≤ (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 0 + ·) ⁻¹' A) :=
    measureReal_nonneg
  have hq1' : (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 1 + ·) ⁻¹' A) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  set W : Ω → ℝ := fun ω ↦ A.indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) (Y ω) with hWdef
  have hWm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] W :=
    ((measurable_one.indicator hA).comp (comap_measurable Y)).stronglyMeasurable
  have hW1 : ∀ ω, |W ω| ≤ 1 := fun ω ↦ by
    simp only [hWdef, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have hYA : MeasurableSet (Y ⁻¹' A) := hYm hA
  have hS1 : MeasurableSet (Y ⁻¹' A ∩ B ⁻¹' {1}) := hYA.inter (hB (measurableSet_singleton 1))
  have hWeq : W = (Y ⁻¹' A).indicator 1 := funext fun _ ↦ rfl
  have hint1 : ∫ ω, W ω ∂P = P.real (Y ⁻¹' A) := by
    rw [hWeq]
    exact integral_indicator_one hYA
  have hsq : ∀ ω, W ω ^ 2 = W ω := fun ω ↦ by
    simp only [hWdef, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have hint2 : ∫ ω, W ω ^ 2 ∂P = P.real (Y ⁻¹' A) := by
    simp_rw [hsq]
    exact hint1
  have hprod : ∀ ω, W ω * (V ω - p) =
      (Y ⁻¹' A ∩ B ⁻¹' {1}).indicator 1 ω - p * (Y ⁻¹' A).indicator 1 ω := by
    intro ω
    simp only [hWdef, hVdef, Set.indicator_apply, Pi.one_apply]
    by_cases h1 : Y ω ∈ A <;> by_cases h2 : B ω = 1 <;> simp [h1, h2]
  have hI1 : Integrable ((Y ⁻¹' A ∩ B ⁻¹' {1}).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hS1
  have hI0 : Integrable ((Y ⁻¹' A).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hYA
  have hI2 : Integrable (fun ω ↦ p * (Y ⁻¹' A).indicator (1 : Ω → ℝ) ω) P := hI0.const_mul p
  have hint3 : ∫ ω, W ω * (V ω - p) ∂P =
      P.real (Y ⁻¹' A ∩ B ⁻¹' {1}) - p * P.real (Y ⁻¹' A) := by
    simp_rw [hprod]
    rw [integral_sub hI1 hI2, integral_const_mul, integral_indicator_one hS1,
      integral_indicator_one hYA]
  have hsplit : P.real (Y ⁻¹' A) =
      P.real (Y ⁻¹' A ∩ B ⁻¹' {0}) + P.real (Y ⁻¹' A ∩ B ⁻¹' {1}) := by
    rw [← measureReal_inter_add_sdiff (s := Y ⁻¹' A) (hB (measurableSet_singleton 0)),
      Set.sdiff_eq, ← preimage_one_eq_compl]
  have hE1' : 0 < 1 - E1 := by linarith
  have hw0 : 0 < ∫ ω, W ω ^ 2 ∂P := by
    rw [hint2, hsplit, hinter 0, hinter 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) hq0',
      mul_le_mul_of_nonneg_left hq1 hp0.le, mul_pos hp0 hE1']
  have hmain := sq_integral_le_mul_varianceCondExp hYm hVm hV1 hWm hW1 hw0
  rw [hmean, hint3, hint2, hsplit, hinter 0, hinter 1] at hmain
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmain
  have hR0 : 0 ≤ varianceCondExp P V Y := varianceCondExp_nonneg (P := P) V Y
  set q0 := (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 0 + ·) ⁻¹' A)
  set q1 := (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 1 + ·) ⁻¹' A)
  have hk0 : 0 ≤ 1 - E1 - E0 := by linarith
  have hd : 1 - E1 - E0 ≤ q1 - q0 := by linarith
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
  have hL : (p * (1 - p) * (1 - E1 - E0)) ^ 2 ≤ (p * q1 - p * ((1 - p) * q0 + p * q1)) ^ 2 := by
    have e : p * q1 - p * ((1 - p) * q0 + p * q1) = p * (1 - p) * (q1 - q0) := by ring
    rw [e]
    exact pow_le_pow_left₀ (mul_nonneg hpp hk0) (mul_le_mul_of_nonneg_left hd hpp) 2
  have hw : (1 - p) * q0 + p * q1 ≤ p + E0 := by
    nlinarith [mul_nonneg hp0.le hq0', mul_le_of_le_one_right hp0.le hq1']
  have h4 : ((1 - p) * q0 + p * q1) * varianceCondExp P V Y ≤ (p + E0) * varianceCondExp P V Y :=
    mul_le_mul_of_nonneg_right hw hR0
  exact hL.trans (hmain.trans h4)

theorem covarianceHSNorm_rare (hB : Measurable B) (hBm : ∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    covarianceHSNorm P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0) = p * (1 - p) := by
  set V : Ω → ℝ := fun ω ↦ if B ω = 1 then (1 : ℝ) else 0 with hVdef
  have hVm : Measurable V :=
    (Measurable.of_discrete (f := fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)).comp hB
  have hVi : Integrable V P := Integrable.of_bound hVm.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      simp only [hVdef]
      split_ifs <;> norm_num)
  have hmean : ∫ ω, V ω ∂P = p := by
    simp only [hVdef]
    rw [integral_comp_label hB (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0), Fin.sum_univ_two,
      hBm, hBm]
    simp
  have hpt : ∀ ω, (V ω - p) ^ 2 = (1 - 2 * p) * V ω + p ^ 2 := fun ω ↦ by
    simp only [hVdef]
    split_ifs <;> ring
  have hsq : ∫ ω, (V ω - p) ^ 2 ∂P = p * (1 - p) := by
    simp_rw [hpt]
    rw [integral_add (hVi.const_mul _) (integrable_const _), integral_const_mul, hmean,
      integral_const, probReal_univ, one_smul]
    ring
  have hin : ∀ ω ω', ⟪V ω - p, V ω' - p⟫ ^ 2 = (V ω - p) ^ 2 * (V ω' - p) ^ 2 :=
    fun ω ω' ↦ by
      rw [Real.inner_apply]
      ring
  unfold covarianceHSNorm
  rw [hmean]
  simp_rw [hin, integral_const_mul, hsq, integral_mul_const, hsq]
  rw [← sq, Real.sqrt_sq (mul_nonneg hp0 (by linarith))]

theorem rare_recovery_le (hB : Measurable B) (hG : Measurable G)
    (hGl : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1))) (hind : IndepFun G B P)
    (hBm : ∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i) :
    varianceCondExp P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0)
      (fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω) ≤ p := by
  have h := varianceCondExp_le_integral_sq (T := B) (χ := ![0, b • EuclideanSpace.single 0 1])
    hB hG Measurable.of_discrete hGl hind (w := fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)
    Measurable.of_discrete (C := 1) (fun τ ↦ by split_ifs <;> norm_num)
  rw [integral_comp_label hB (fun i : Fin 2 ↦ (if i = 1 then (1 : ℝ) else 0) ^ 2),
    Fin.sum_univ_two, hBm, hBm] at h
  simpa using h

end

theorem varianceCondExp_affine {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin 1)}
    {χ : α → EuclideanSpace ℝ (Fin 1)} (hT : Measurable T) (hG : Measurable G)
    (hχ : Measurable χ) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)))
    (hind : IndepFun G T P) {w : α → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ τ, |w τ| ≤ C)
    (c k : ℝ) :
    varianceCondExp P (fun ω ↦ c * w (T ω) - k) (fun ω ↦ χ (T ω) + G ω) =
      c ^ 2 * varianceCondExp P (fun ω ↦ w (T ω)) (fun ω ↦ χ (T ω) + G ω) := by
  have hcC : ∀ τ, |c * w τ - k| ≤ |c| * C + |k| := fun τ ↦ by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC τ) (abs_nonneg c)
  have hwi : Integrable (fun ω ↦ w (T ω)) P := Integrable.of_bound
    (hw.comp hT).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hC (T ω)))
  rw [varianceCondExp_real_eq hT hG hχ hGlaw hind (w := fun τ ↦ c * w τ - k)
    ((measurable_const.mul hw).sub_const k) hcC, varianceCondExp_real_eq hT hG hχ hGlaw hind hw hC,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have e : (fun ω ↦ c * w (T ω) - k - ∫ ω', (c * w (T ω') - k) ∂P) =
      fun ω ↦ c * (w (T ω) - ∫ ω', w (T ω') ∂P) := by
    funext ω
    rw [integral_sub (hwi.const_mul c) (integrable_const k), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  simp only
  rw [e, likelihood_const_mul]
  ring

theorem tendsto_sqrt_eight_log : Tendsto (fun p : ℝ ↦ √(8 * log (1 / p))) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun p : ℝ ↦ log (1 / p)) (𝓝[>] 0) atTop := by
    refine (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).congr' ?_
    filter_upwards with p
    simp [one_div, log_inv]
  exact tendsto_sqrt_atTop.comp (h1.const_mul_atTop (by norm_num : (0 : ℝ) < 8))

theorem rare_recovery_ratio {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : Ω → Fin 2) (G : Ω → EuclideanSpace ℝ (Fin 1)),
      Measurable B → Measurable G → P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) →
      IndepFun G B P → (∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i) →
      |varianceCondExp P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0)
        (fun ω ↦ ![0, √(8 * log (1 / p)) • EuclideanSpace.single 0 1] (B ω) + G ω) / p - 1| <
        ε := by
  have hb := tendsto_sqrt_eight_log
  have hpL : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun p : ℝ ↦ exp (-(√(8 * log (1 / p)) / 2 + 1 / 2))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right _ (1 / 2) (hb.atTop_div_const two_pos))
  have he1 : Tendsto (fun p : ℝ ↦ exp (-((√(8 * log (1 / p)) / 2 - 1) ^ 2 / 2))) (𝓝[>] 0)
      (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ (-1) (hb.atTop_div_const two_pos))).atTop_div_const
        two_pos).congr fun p ↦ by simp [sub_eq_add_neg])
  have hL : Tendsto (fun p : ℝ ↦ (1 - p) ^ 2 *
      (1 - exp (-((√(8 * log (1 / p)) / 2 - 1) ^ 2 / 2)) -
        p * exp (-(√(8 * log (1 / p)) / 2 + 1 / 2))) ^ 2 /
      (1 + exp (-(√(8 * log (1 / p)) / 2 + 1 / 2)))) (𝓝[>] 0)
      (𝓝 ((1 - 0) ^ 2 * (1 - 0 - 0 * 0) ^ 2 / (1 + 0))) :=
    (((tendsto_const_nhds.sub hpL).pow 2).mul
      (((tendsto_const_nhds.sub he1).sub (hpL.mul hr)).pow 2)).div
      (tendsto_const_nhds.add hr) (by norm_num)
  rw [show ((1 : ℝ) - 0) ^ 2 * (1 - 0 - 0 * 0) ^ 2 / (1 + 0) = 1 by norm_num] at hL
  have hk : Tendsto (fun p : ℝ ↦ exp (-((√(8 * log (1 / p)) / 2 - 1) ^ 2 / 2)) +
      p * exp (-(√(8 * log (1 / p)) / 2 + 1 / 2))) (𝓝[>] 0) (𝓝 (0 + 0 * 0)) :=
    he1.add (hpL.mul hr)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    hb.eventually (eventually_gt_atTop 2), hL.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith)),
    hk.eventually (gt_mem_nhds (show (0 : ℝ) + 0 * 0 < 1 by norm_num))] with p hp hb2 hLp hkp
  intro Ω _ P _ B G hB hG hGl hind hBm
  obtain ⟨hp0, hp2⟩ := hp
  set b := √(8 * log (1 / p)) with hbdef
  have hlog : 0 ≤ log (1 / p) := log_nonneg (one_le_one_div hp0 (by linarith))
  have hbsq : b ^ 2 = 8 * log (1 / p) := Real.sq_sqrt (by positivity)
  have hexpb : exp (-(b ^ 2 / 8)) = p := by
    rw [hbsq, show -(8 * log (1 / p) / 8) = log p by rw [one_div, log_inv]; ring, exp_log hp0]
  have hc : 0 < b / 2 + 1 := by linarith
  have hcb : b / 2 + 1 < b := by linarith
  have hbc : b - (b / 2 + 1) = b / 2 - 1 := by ring
  have hE0 : exp (-((b / 2 + 1) ^ 2 / 2)) = p * exp (-(b / 2 + 1 / 2)) := by
    rw [show -((b / 2 + 1) ^ 2 / 2) = -(b ^ 2 / 8) + -(b / 2 + 1 / 2) by ring, exp_add, hexpb]
  have hk' : exp (-((b - (b / 2 + 1)) ^ 2 / 2)) + exp (-((b / 2 + 1) ^ 2 / 2)) < 1 := by
    rw [hbc, hE0]
    exact hkp
  have h := rare_recovery_threshold hB hG hGl hind hBm hp0 (by linarith) hc hcb hk'
  rw [hbc, hE0] at h
  have hup := rare_recovery_le (b := b) hB hG hGl hind hBm
  set R := varianceCondExp P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0)
    (fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω)
  set r := exp (-(b / 2 + 1 / 2))
  set e1 := exp (-((b / 2 - 1) ^ 2 / 2))
  have hr0 : 0 < r := exp_pos _
  have hlow : (1 - p) ^ 2 * (1 - e1 - p * r) ^ 2 / (1 + r) ≤ R / p := by
    rw [div_le_div_iff₀ (by linarith) hp0]
    have h' : p * ((1 - p) ^ 2 * (1 - e1 - p * r) ^ 2 * p) ≤ p * (R * (1 + r)) := by
      have e2 : p * ((1 - p) ^ 2 * (1 - e1 - p * r) ^ 2 * p) =
          (p * (1 - p) * (1 - e1 - p * r)) ^ 2 := by
        ring
      have e3 : p * (R * (1 + r)) = (p + p * r) * R := by ring
      rw [e2, e3]
      exact h
    exact le_of_mul_le_mul_left h' hp0
  have hle : R / p ≤ 1 := (div_le_one hp0).2 hup
  rw [abs_sub_lt_iff]
  constructor <;> linarith

theorem rare_linear_remainder {K δ : ℝ} (hK : K < 4) (hδ : 0 < δ) :
    ∃ (p : ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Ω → Fin 2) (G : Ω → EuclideanSpace ℝ (Fin 1)), 0 < p ∧ p < 1 ∧ Measurable B ∧
      Measurable G ∧ P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) ∧ IndepFun G B P ∧
      (∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i) ∧ ∃ J : ℝ, 0 ≤ J ∧ J ≤ δ ∧
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (P.map fun ω ↦ ![0, √(8 * log (1 / p)) • EuclideanSpace.single 0 1] (B ω) + G ω) =
        ENNReal.ofReal J ∧
      2 * covarianceHSNorm P (fun ω ↦ 2 * (if B ω = 1 then (1 : ℝ) else 0) - 1) * √J + K * J <
        varianceCondExp P (fun ω ↦ 2 * (if B ω = 1 then (1 : ℝ) else 0) - 1)
          (fun ω ↦ ![0, √(8 * log (1 / p)) • EuclideanSpace.single 0 1] (B ω) + G ω) := by
  set K' := max K 0 with hK'def
  have hK' : K' < 4 := max_lt hK (by norm_num)
  set g := 4 - K' with hgdef
  have hg : 0 < g := by linarith
  have hf1 : Tendsto (fun p : ℝ ↦ -log (1 - p)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun p : ℝ ↦ -log (1 - p)) 0 :=
      ((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg
    simpa using h.tendsto
  have hf3 : Tendsto (fun p : ℝ ↦ 8 * p + 8 * √(2 * p)) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun p : ℝ ↦ 8 * p + 8 * √(2 * p) :=
      (continuous_const.mul continuous_id).add
        (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))
    simpa using h.tendsto 0
  have e1 : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have e2 := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    ((hf1.eventually (gt_mem_nhds hδ)).and
      (hf3.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 3 * g / 4))))
  obtain ⟨p, ⟨hp0, hp2⟩, ⟨hl1, hl3⟩, hR⟩ :=
    (e1.and (e2.and (rare_recovery_ratio (by linarith : (0 : ℝ) < g / 16)))).exists
  have hm : ∀ i, 0 < ![1 - p, p] i := by
    intro i
    fin_cases i <;> simp <;> linarith
  have hm1 : ∑ i, ![1 - p, p] i = 1 := by simp [Fin.sum_univ_two]
  obtain ⟨Ω, _, P, _, B, G, hB, hG, hBs, hGl, hind⟩ := exists_label_law hm hm1 1
  have hBm : ∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i := fun i ↦ by
    rw [measureReal_def, hBs i, ENNReal.toReal_ofReal (hm i).le]
  have hRW := hR Ω P B G hB hG hGl hind hBm
  set b := √(8 * log (1 / p)) with hbdef
  have hs1 : 0 ≤ -log (1 - p) := by
    have := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith)
    linarith
  have hJk := (rare_klDiv_le (b := b) hB hG hGl hind hBm hp0 (by linarith)).2
  set J := (klDiv (stdGaussian (EuclideanSpace ℝ (Fin 1)))
    (P.map fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω)).toReal with hJdef
  have hJeq : klDiv (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (P.map fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω) = ENNReal.ofReal J :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJk)).symm
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hJl : J ≤ -log (1 - p) := ENNReal.toReal_le_of_le_ofReal hs1 hJk
  have hJp : J ≤ p + 2 * p ^ 2 := by
    have hlo := one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 - p)
    have hinv : (1 - p)⁻¹ ≤ 1 + p + 2 * p ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg p) (by linarith : (0 : ℝ) ≤ 1 - 2 * p)]
    linarith
  have hRV := varianceCondExp_affine (T := B) (χ := ![0, b • EuclideanSpace.single 0 1]) hB hG
    Measurable.of_discrete hGl hind (w := fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)
    Measurable.of_discrete (C := 1) (fun τ ↦ by split_ifs <;> norm_num) 2 1
  have hVm : Measurable fun ω ↦ 2 * (if B ω = 1 then (1 : ℝ) else 0) - 1 :=
    (Measurable.of_discrete (f := fun i : Fin 2 ↦ 2 * (if i = 1 then (1 : ℝ) else 0) - 1)).comp hB
  have hmeanV : ∫ ω, (2 * (if B ω = 1 then (1 : ℝ) else 0) - 1) ∂P = 2 * p - 1 := by
    rw [integral_comp_label hB (fun i : Fin 2 ↦ 2 * (if i = 1 then (1 : ℝ) else 0) - 1),
      Fin.sum_univ_two, hBm, hBm]
    simp
    ring
  have hC := covarianceHSNorm_le_integral_sq (P := P) (H := ℝ) hVm.stronglyMeasurable
    (fun ω ↦ by
      rw [Real.norm_eq_abs]
      split_ifs <;> norm_num)
  rw [hmeanV, integral_comp_label hB
    (fun i : Fin 2 ↦ ‖2 * (if i = 1 then (1 : ℝ) else 0) - 1 - (2 * p - 1)‖ ^ 2),
    Fin.sum_univ_two, hBm, hBm] at hC
  have hC4 : covarianceHSNorm P (fun ω ↦ 2 * (if B ω = 1 then (1 : ℝ) else 0) - 1) ≤ 4 * p := by
    refine hC.trans ?_
    norm_num [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg p]
  have hC0 : 0 ≤ covarianceHSNorm P (fun ω ↦ 2 * (if B ω = 1 then (1 : ℝ) else 0) - 1) :=
    Real.sqrt_nonneg _
  set C := covarianceHSNorm P (fun ω ↦ 2 * (if B ω = 1 then (1 : ℝ) else 0) - 1)
  set RW := varianceCondExp P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0)
    (fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω)
  have hRW4 : (1 - g / 16) * p < RW := by
    have h1 := (abs_sub_lt_iff.1 hRW).2
    exact (lt_div_iff₀ hp0).1 (by linarith)
  have hsJ : √J ≤ √(2 * p) := Real.sqrt_le_sqrt (by nlinarith)
  have t1 : C * √J ≤ 4 * p * √(2 * p) :=
    mul_le_mul hC4 hsJ (Real.sqrt_nonneg _) (by linarith)
  have t2 : K * J ≤ K' * (p + 2 * p ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_max_left K 0) hJ0).trans
      (mul_le_mul_of_nonneg_left hJp (le_max_right K 0))
  have t3 : K' * (p + 2 * p ^ 2) ≤ K' * p + 8 * p ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - K') (sq_nonneg p)]
  have t4 := mul_lt_mul_of_pos_left hl3 hp0
  refine ⟨p, Ω, inferInstance, P, inferInstance, B, G, hp0, by linarith, hB, hG, hGl, hind, hBm,
    J, hJ0, by linarith, hJeq, ?_⟩
  rw [hRV]
  rw [hgdef] at t4 hRW4
  linarith

end P0047
