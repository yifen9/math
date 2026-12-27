module

public import P0047.Shift

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped Topology ENNReal RealInnerProductSpace

theorem covarianceHSNorm_le_integral_sq {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {V : Ω → H} (hV : StronglyMeasurable V) (hV1 : ∀ ω, ‖V ω‖ ≤ 1) :
    covarianceHSNorm P V ≤ ∫ ω, ‖V ω - ∫ x, V x ∂P‖ ^ 2 ∂P := by
  unfold covarianceHSNorm
  set c := ∫ x, V x ∂P
  have hc1 : ‖c‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 1) (ae_of_all _ hV1)
    rwa [probReal_univ, mul_one] at this
  have hint : Integrable (fun ω ↦ ‖V ω - c‖ ^ 2) P := by
    refine Integrable.of_bound ((hV.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
      4 (ae_of_all _ fun ω ↦ ?_)
    have h1 : ‖V ω - c‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hV1 ω])
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (V ω - c)]
  have hinner : ∀ ω, ∫ ω', ⟪V ω - c, V ω' - c⟫ ^ 2 ∂P ≤
      ‖V ω - c‖ ^ 2 * ∫ ω', ‖V ω' - c‖ ^ 2 ∂P := by
    intro ω
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hint.const_mul _)
      (ae_of_all _ fun ω' ↦ ?_)
    have h1 := abs_real_inner_le_norm (V ω - c) (V ω' - c)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    exact h2
  have hdouble : ∫ ω, ∫ ω', ⟪V ω - c, V ω' - c⟫ ^ 2 ∂P ∂P ≤
      (∫ ω, ‖V ω - c‖ ^ 2 ∂P) ^ 2 := by
    calc ∫ ω, ∫ ω', ⟪V ω - c, V ω' - c⟫ ^ 2 ∂P ∂P ≤
        ∫ ω, ‖V ω - c‖ ^ 2 * ∫ ω', ‖V ω' - c‖ ^ 2 ∂P ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (hint.mul_const _) (ae_of_all _ hinner)
      _ = (∫ ω, ‖V ω - c‖ ^ 2 ∂P) ^ 2 := by rw [integral_mul_const, sq]
  calc √(∫ ω, ∫ ω', ⟪V ω - c, V ω' - c⟫ ^ 2 ∂P ∂P) ≤ √((∫ ω, ‖V ω - c‖ ^ 2 ∂P) ^ 2) :=
        Real.sqrt_le_sqrt hdouble
    _ = ∫ ω, ‖V ω - c‖ ^ 2 ∂P := Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)

section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem sq_integral_mul_le_mul {W g : Ω → ℝ} (hW2 : Integrable (fun ω ↦ W ω ^ 2) P)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) (hWg : Integrable (fun ω ↦ W ω * g ω) P)
    (hw : 0 < ∫ ω, W ω ^ 2 ∂P) :
    (∫ ω, W ω * g ω ∂P) ^ 2 ≤ (∫ ω, W ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by
  set e := ∫ ω, W ω * g ω ∂P
  set w := ∫ ω, W ω ^ 2 ∂P
  set s := e / w
  have hs : s * w = e := div_mul_cancel₀ e hw.ne'
  have key : ∫ ω, (2 * s * (W ω * g ω) - s ^ 2 * W ω ^ 2) ∂P ≤ ∫ ω, g ω ^ 2 ∂P := by
    refine integral_mono ((hWg.const_mul (2 * s)).sub (hW2.const_mul (s ^ 2))) hg2 fun ω ↦ ?_
    nlinarith [sq_nonneg (g ω - s * W ω)]
  rw [integral_sub (hWg.const_mul (2 * s)) (hW2.const_mul (s ^ 2)), integral_const_mul,
    integral_const_mul] at key
  have h1 := mul_le_mul_of_nonneg_left key hw.le
  have h2 : w * (2 * s * e - s ^ 2 * w) = e ^ 2 := by
    rw [show w * (2 * s * e - s ^ 2 * w) = 2 * e * (s * w) - (s * w) ^ 2 by ring, hs]
    ring
  linarith

theorem sq_integral_le_mul_varianceCondExp {V : Ω → ℝ} {Y : Ω → E} {W : Ω → ℝ}
    (hY : Measurable Y) (hV : Measurable V) (hV1 : ∀ ω, |V ω| ≤ 1)
    (hW : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] W) (hW1 : ∀ ω, |W ω| ≤ 1)
    (hw : 0 < ∫ ω, W ω ^ 2 ∂P) :
    (∫ ω, W ω * (V ω - ∫ x, V x ∂P) ∂P) ^ 2 ≤
      (∫ ω, W ω ^ 2 ∂P) * varianceCondExp P V Y := by
  have hm : MeasurableSpace.comap Y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hY.comap_le
  have hWm : Measurable W := hW.measurable.mono hm le_rfl
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hV1 ω)
  have hWi : Integrable W P := Integrable.of_bound hWm.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hW1 ω)
  have hWVi : Integrable (W * V) P := Integrable.of_bound (hWm.mul hV).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (W ω), abs_nonneg (V ω), hW1 ω, hV1 ω])
  have hWV : Integrable (fun ω ↦ W ω * V ω) P := hWVi
  set c := ∫ x, V x ∂P with hc
  have hc1 : |c| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs (V ω)).trans_le (hV1 ω))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  set f := P[V | MeasurableSpace.comap Y inferInstance] with hf
  have hfm : StronglyMeasurable f := stronglyMeasurable_condExp.mono hm
  have hf1 : ∀ᵐ ω ∂P, |f ω| ≤ 1 := by
    have := ae_bdd_norm_condExp_of_ae_bdd_norm (μ := P) (m := MeasurableSpace.comap Y inferInstance)
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs (V ω)).trans_le (hV1 ω))
    simpa [Real.norm_eq_abs, hf] using this
  have hR : varianceCondExp P V Y = ∫ ω, (f ω - c) ^ 2 ∂P := by
    unfold varianceCondExp
    simp only [Real.norm_eq_abs, sq_abs, hf, hc]
  have hg2 : Integrable (fun ω ↦ (f ω - c) ^ 2) P := Integrable.of_bound
    ((hfm.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2) 4 (by
      filter_upwards [hf1] with ω hω
      have h2 : |f ω - c| ≤ 2 := (abs_sub _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg (f ω - c)])
  have hW2 : Integrable (fun ω ↦ W ω ^ 2) P := Integrable.of_bound
    (hWm.aestronglyMeasurable.pow 2) 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hW1 ω))
  have hWf : Integrable (fun ω ↦ W ω * f ω) P := Integrable.of_bound
    (hWm.aestronglyMeasurable.mul hfm.aestronglyMeasurable) 1 (by
      filter_upwards [hf1] with ω hω
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (W ω), abs_nonneg (f ω), hW1 ω])
  have hWg : Integrable (fun ω ↦ W ω * (f ω - c)) P := by
    simp_rw [mul_sub]
    exact hWf.sub (hWi.mul_const c)
  have hce : P[W * V | MeasurableSpace.comap Y inferInstance] =ᵐ[P] W * f :=
    condExp_mul_of_stronglyMeasurable_left hW hWVi hVi
  have e3 : ∫ ω, W ω * V ω ∂P = ∫ ω, W ω * f ω ∂P :=
    (integral_condExp (f := W * V) hm).symm.trans (integral_congr_ae hce)
  have e1 : ∫ ω, W ω * (V ω - c) ∂P = ∫ ω, W ω * V ω ∂P - (∫ ω, W ω ∂P) * c := by
    simp_rw [mul_sub]
    rw [integral_sub hWV (hWi.mul_const c), integral_mul_const]
  have e2 : ∫ ω, W ω * (f ω - c) ∂P = ∫ ω, W ω * f ω ∂P - (∫ ω, W ω ∂P) * c := by
    simp_rw [mul_sub]
    rw [integral_sub hWf (hWi.mul_const c), integral_mul_const]
  rw [e1, e3, ← e2, hR]
  exact sq_integral_mul_le_mul hW2 hg2 hWg hw

theorem measureReal_le_exp_of_le_inner {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | s ≤ ⟪t, z⟫} ≤ exp (‖t‖ ^ 2 / 2 - s) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (f := fun z ↦ exp ⟪t, z⟫) (ae_of_all _ fun z ↦ (exp_pos _).le) (integrable_exp_inner t)
    (exp s)
  rw [integral_exp_inner] at h
  have e : {z : EuclideanSpace ℝ (Fin d) | exp s ≤ exp ⟪t, z⟫} = {z | s ≤ ⟪t, z⟫} :=
    Set.ext fun z ↦ exp_le_exp
  rw [e] at h
  rw [exp_sub, le_div_iff₀ (exp_pos s), mul_comm]
  exact h

end

theorem klFun_exp_div (u : ℝ) : klFun (exp u) / exp u = u + exp (-u) - 1 := by
  have hne : exp u ≠ 0 := (exp_pos u).ne'
  rw [klFun, Real.log_exp, Real.exp_neg, div_eq_iff hne]
  have := inv_mul_cancel₀ hne
  linear_combination (-1 : ℝ) * this

theorem integral_klFun_likelihoodRatio {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, klFun (likelihoodRatio x y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = ‖x‖ ^ 2 / 2 := by
  have hr : Continuous fun y ↦ likelihoodRatio x y :=
    continuous_likelihoodRatio.comp (continuous_const.prodMk continuous_id)
  have hg : StronglyMeasurable fun y ↦ klFun (likelihoodRatio x y) / likelihoodRatio x y :=
    ((continuous_klFun.comp hr).div hr fun y ↦ (likelihoodRatio_pos x y).ne').stronglyMeasurable
  have h := integral_comp_add_stdGaussian x hg
  have e1 : ∀ y, likelihoodRatio x y • (klFun (likelihoodRatio x y) / likelihoodRatio x y) =
      klFun (likelihoodRatio x y) := fun y ↦ by
    rw [smul_eq_mul, mul_div_cancel₀ _ (likelihoodRatio_pos x y).ne']
  simp_rw [e1] at h
  rw [← h]
  have e2 : ∀ z, klFun (likelihoodRatio x (x + z)) / likelihoodRatio x (x + z) =
      ‖x‖ ^ 2 / 2 + ⟪x, z⟫ + exp (-(‖x‖ ^ 2 / 2)) * exp ⟪-x, z⟫ - 1 := by
    intro z
    have hk := klFun_exp_div (⟪x, x + z⟫ - ‖x‖ ^ 2 / 2)
    have hu : ⟪x, x + z⟫ - ‖x‖ ^ 2 / 2 = ‖x‖ ^ 2 / 2 + ⟪x, z⟫ := by
      rw [inner_add_right, real_inner_self_eq_norm_sq]
      ring
    show klFun (exp (⟪x, x + z⟫ - ‖x‖ ^ 2 / 2)) / exp (⟪x, x + z⟫ - ‖x‖ ^ 2 / 2) =
      ‖x‖ ^ 2 / 2 + ⟪x, z⟫ + exp (-(‖x‖ ^ 2 / 2)) * exp ⟪-x, z⟫ - 1
    rw [hk, hu, neg_add, exp_add, ← inner_neg_left]
  simp_rw [e2]
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2 + ⟪x, z⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const _).add (integrable_inner_stdGaussian x)
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ exp (-(‖x‖ ^ 2 / 2)) * exp ⟪-x, z⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := (integrable_exp_inner (-x)).const_mul _
  have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ 2 / 2 + ⟪x, z⟫ + exp (-(‖x‖ ^ 2 / 2)) * exp ⟪-x, z⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := h1.add h2
  rw [integral_sub h12 (integrable_const 1), integral_add h1 h2,
    integral_add (integrable_const _) (integrable_inner_stdGaussian x), integral_const_mul,
    integral_exp_inner, norm_neg, integral_inner_stdGaussian, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, ← exp_add, neg_add_cancel, exp_zero]
  ring

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Fin 2}
  {G : Ω → EuclideanSpace ℝ (Fin 1)} {p b : ℝ}

theorem rare_klDiv_le (hB : Measurable B) (hG : Measurable G)
    (hGl : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1))) (hind : IndepFun G B P)
    (hBm : ∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i) (hp0 : 0 < p) (hp1 : p < 1) :
    klDiv (P.map fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) ≤ ENNReal.ofReal (p * (b ^ 2 / 2)) ∧
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (P.map fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω) ≤
        ENNReal.ofReal (-log (1 - p)) := by
  set v : EuclideanSpace ℝ (Fin 1) := b • EuclideanSpace.single 0 1 with hv
  have hm : ∀ i, 0 ≤ ![1 - p, p] i := by
    intro i
    fin_cases i <;> simp <;> linarith
  have hm1 : ∑ i, ![1 - p, p] i = 1 := by simp [Fin.sum_univ_two]
  obtain ⟨hK1, hK2⟩ := klDiv_atomicMixture_eq hB hG hGl hind hBm hm hm1 ![0, v]
  obtain ⟨hi1, hi2⟩ := integrable_divergence_atomicMixture hm hm1 ![0, v]
  have hS : ∀ y, ∑ i, ![1 - p, p] i * likelihoodRatio (![0, v] i) y =
      1 - p + p * likelihoodRatio v y := by
    intro y
    simp [Fin.sum_univ_two, likelihoodRatio]
  have hrv : Integrable (fun y ↦ klFun (likelihoodRatio v y))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
    have h := (integrable_divergence_atomicMixture (n := 1) (m := ![1]) (fun _ ↦ by simp)
      (by simp) ![v]).1
    exact h.congr (ae_of_all _ fun y ↦ by simp)
  have hnv : ‖v‖ ^ 2 = b ^ 2 := by
    rw [hv, norm_smul, norm_single_one, mul_one, Real.norm_eq_abs, sq_abs]
  constructor
  · rw [hK1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ y, klFun (∑ i, ![1 - p, p] i * likelihoodRatio (![0, v] i) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) ≤
        ∫ y, p * klFun (likelihoodRatio v y) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
          refine integral_mono hi1 (hrv.const_mul p) fun y ↦ ?_
          show klFun (∑ i, ![1 - p, p] i * likelihoodRatio (![0, v] i) y) ≤
            p * klFun (likelihoodRatio v y)
          rw [hS y]
          have h := convexOn_klFun.2 (mem_Ici.2 zero_le_one : (1 : ℝ) ∈ Ici 0)
            (mem_Ici.2 (likelihoodRatio_pos v y).le) (by linarith : (0 : ℝ) ≤ 1 - p) hp0.le
            (by ring)
          simp only [smul_eq_mul, mul_one, klFun_one, mul_zero, zero_add] at h
          exact h
      _ = p * (b ^ 2 / 2) := by rw [integral_const_mul, integral_klFun_likelihoodRatio, hnv]
  · rw [hK2]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr := integrable_likelihoodRatio (d := 1) v
    calc ∫ y, (∑ i, ![1 - p, p] i * likelihoodRatio (![0, v] i) y - 1 -
            log (∑ i, ![1 - p, p] i * likelihoodRatio (![0, v] i) y))
          ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) ≤
        ∫ y, (p * likelihoodRatio v y - (p + log (1 - p)))
          ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
          refine integral_mono hi2 ((hr.const_mul p).sub (integrable_const _)) fun y ↦ ?_
          show ∑ i, ![1 - p, p] i * likelihoodRatio (![0, v] i) y - 1 -
              log (∑ i, ![1 - p, p] i * likelihoodRatio (![0, v] i) y) ≤
            p * likelihoodRatio v y - (p + log (1 - p))
          rw [hS y]
          have hq := mul_nonneg hp0.le (likelihoodRatio_pos v y).le
          have hl := log_le_log (by linarith : (0 : ℝ) < 1 - p)
            (by linarith : 1 - p ≤ 1 - p + p * likelihoodRatio v y)
          linarith
      _ = -log (1 - p) := by
          rw [integral_sub (hr.const_mul p) (integrable_const _), integral_const_mul,
            integral_likelihoodRatio, integral_const, probReal_univ, one_smul]
          ring

theorem rare_recovery_bounds (hB : Measurable B) (hG : Measurable G)
    (hGl : P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1))) (hind : IndepFun G B P)
    (hBm : ∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    (hbp : exp (-(b ^ 2 / 8)) ≤ p) :
    p / 16 ≤ varianceCondExp P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0)
        (fun ω ↦ ![0, b • EuclideanSpace.single 0 1] (B ω) + G ω) ∧
      covarianceHSNorm P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0) ≤ p := by
  set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he0
  set x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, b • e0] with hx
  set Y : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ x (B ω) + G ω with hY
  set V : Ω → ℝ := fun ω ↦ if B ω = 1 then (1 : ℝ) else 0 with hVdef
  have hYm : Measurable Y := ((Measurable.of_discrete (f := x)).comp hB).add hG
  have hVm : Measurable V :=
    (Measurable.of_discrete (f := fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)).comp hB
  have hV1 : ∀ ω, |V ω| ≤ 1 := fun ω ↦ by
    simp only [hVdef]
    split_ifs <;> norm_num
  have hVi : Integrable V P := Integrable.of_bound hVm.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hV1 ω)
  have hmean : ∫ ω, V ω ∂P = p := by
    simp only [hVdef]
    rw [integral_comp_label hB (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0), Fin.sum_univ_two,
      hBm, hBm]
    simp
  have hC : covarianceHSNorm P V ≤ p := by
    have h := covarianceHSNorm_le_integral_sq (P := P) (H := ℝ) hVm.stronglyMeasurable
      (fun ω ↦ by rw [Real.norm_eq_abs]; exact hV1 ω)
    rw [hmean] at h
    have hpt : ∀ ω, ‖V ω - p‖ ^ 2 = (1 - 2 * p) * V ω + p ^ 2 := fun ω ↦ by
      simp only [hVdef, Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
    simp_rw [hpt] at h
    rw [integral_add (hVi.const_mul _) (integrable_const _), integral_const_mul, hmean,
      integral_const, probReal_univ, one_smul] at h
    nlinarith
  refine ⟨?_, hC⟩
  set t : EuclideanSpace ℝ (Fin 1) := (b / 2) • e0 with ht
  set A : Set (EuclideanSpace ℝ (Fin 1)) := {y | b ^ 2 / 4 ≤ ⟪t, y⟫} with hAdef
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable
  have hnt : ‖t‖ ^ 2 = b ^ 2 / 4 := by
    rw [ht, he0, norm_smul, norm_single_one, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hexp : exp (‖t‖ ^ 2 / 2 - b ^ 2 / 4) ≤ p := by
    rw [hnt]
    refine le_trans (le_of_eq ?_) hbp
    congr 1
    ring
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
  have hq0 : (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 0 + ·) ⁻¹' A) ≤ p := by
    have e : (x 0 + ·) ⁻¹' A = {z | b ^ 2 / 4 ≤ ⟪t, z⟫} := by
      ext z
      simp [hx, hAdef]
    rw [e]
    exact (measureReal_le_exp_of_le_inner t (b ^ 2 / 4)).trans hexp
  have hq1 : 1 - p ≤ (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 1 + ·) ⁻¹' A) := by
    have hS1 : MeasurableSet ((x 1 + ·) ⁻¹' A) := measurable_const_add (x 1) hA
    have htb : ⟪t, b • e0⟫ = b ^ 2 / 2 := by
      rw [ht, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he0,
        norm_single_one]
      ring
    have hsub : ((x 1 + ·) ⁻¹' A)ᶜ ⊆ {z | b ^ 2 / 4 ≤ ⟪-t, z⟫} := by
      intro z hz
      have hz1 : ¬ (b ^ 2 / 4 ≤ ⟪t, x 1 + z⟫) := hz
      have hx1 : x 1 = b • e0 := rfl
      rw [hx1, inner_add_right, htb, not_le] at hz1
      show b ^ 2 / 4 ≤ ⟪-t, z⟫
      rw [inner_neg_left]
      linarith
    have h1 := measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin 1))) hsub
    have h2 := measureReal_le_exp_of_le_inner (-t) (b ^ 2 / 4)
    rw [norm_neg] at h2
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
    rw [← measureReal_inter_add_sdiff (s := Y ⁻¹' A) (hB (measurableSet_singleton 0)), Set.sdiff_eq,
      ← preimage_one_eq_compl]
  have hw0 : 0 < ∫ ω, W ω ^ 2 ∂P := by
    rw [hint2, hsplit, hinter 0, hinter 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) hq0',
      mul_le_mul_of_nonneg_left hq1 hp0.le]
  have hmain := sq_integral_le_mul_varianceCondExp hYm hVm hV1 hWm hW1 hw0
  rw [hmean, hint3, hint2, hsplit, hinter 0, hinter 1] at hmain
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmain
  have hR0 : 0 ≤ varianceCondExp P V Y := varianceCondExp_nonneg (P := P) V Y
  set q0 := (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 0 + ·) ⁻¹' A)
  set q1 := (stdGaussian (EuclideanSpace ℝ (Fin 1))).real ((x 1 + ·) ⁻¹' A)
  have a1 : 3 * p / 4 ≤ p * (1 - p) := by nlinarith [mul_le_mul_of_nonneg_left hp4 hp0.le]
  have a2 : 1 / 2 ≤ q1 - q0 := by linarith
  have he1 : 3 * p / 8 ≤ p * q1 - p * ((1 - p) * q0 + p * q1) := by
    have e : p * q1 - p * ((1 - p) * q0 + p * q1) = p * (1 - p) * (q1 - q0) := by ring
    rw [e]
    calc 3 * p / 8 = 3 * p / 4 * (1 / 2) := by ring
      _ ≤ p * (1 - p) * (q1 - q0) :=
          mul_le_mul a1 a2 (by norm_num) (mul_nonneg hp0.le (by linarith))
  have hw : (1 - p) * q0 + p * q1 ≤ 2 * p := by
    nlinarith [mul_nonneg hp0.le hq0', mul_le_of_le_one_right hp0.le hq1']
  have h3 : (3 * p / 8) ^ 2 ≤ ((1 - p) * q0 + p * q1) * varianceCondExp P V Y :=
    (pow_le_pow_left₀ (by linarith) he1 2).trans hmain
  have h4 : ((1 - p) * q0 + p * q1) * varianceCondExp P V Y ≤ 2 * p * varianceCondExp P V Y :=
    mul_le_mul_of_nonneg_right hw hR0
  nlinarith

end

theorem mul_lt_of_bounds {K C J R p s : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ p) (hp : 0 < p) (hJ : J ≤ s)
    (hs : (|K| + 1) * √s < 1 / 16) (hR : p / 16 ≤ R) : K * C * √J < R := by
  have hsJ : √J ≤ √s := Real.sqrt_le_sqrt hJ
  have h1 : C * √J ≤ p * √s := mul_le_mul hC hsJ (Real.sqrt_nonneg _) hp.le
  have h2 : K * (C * √J) ≤ |K| * (C * √J) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg hC0 (Real.sqrt_nonneg _))
  have h3 : |K| * (C * √J) ≤ (|K| + 1) * (p * √s) :=
    mul_le_mul (by linarith [abs_nonneg K]) h1 (mul_nonneg hC0 (Real.sqrt_nonneg _))
      (by positivity)
  have h4 : (|K| + 1) * (p * √s) = p * ((|K| + 1) * √s) := by ring
  have h5 : p * ((|K| + 1) * √s) < p * (1 / 16) := mul_lt_mul_of_pos_left hs hp
  have h6 : K * C * √J = K * (C * √J) := by ring
  linarith

theorem cor_rare_label (K δ : ℝ) (hδ : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X G : Ω → EuclideanSpace ℝ (Fin 1)) (V : Ω → ℝ), Measurable X ∧ Measurable G ∧
      Measurable V ∧ (∀ ω, |V ω| ≤ 1) ∧ P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) ∧
      IndepFun G (fun ω ↦ (X ω, V ω)) P ∧
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin 1))) (P.map (X + G)) ≤ ENNReal.ofReal δ ∧
      klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin 1))) ≤ ENNReal.ofReal δ ∧
      K * covarianceHSNorm P V *
        √(klDiv (stdGaussian (EuclideanSpace ℝ (Fin 1))) (P.map (X + G))).toReal <
        varianceCondExp P V (X + G) ∧
      K * covarianceHSNorm P V *
        √(klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin 1)))).toReal <
        varianceCondExp P V (X + G) := by
  have hf1 : Tendsto (fun p : ℝ ↦ -log (1 - p)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun p : ℝ ↦ -log (1 - p)) 0 :=
      ((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg
    simpa using h.tendsto
  have hf2 : Tendsto (fun p : ℝ ↦ 4 * negMulLog p) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_negMulLog.tendsto 0).const_mul 4
  have hK0 : (|K| + 1) * √0 < 1 / 16 := by
    rw [Real.sqrt_zero, mul_zero]
    norm_num
  have e1 : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Ioo 0 (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  have e2 := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    ((hf1.eventually (gt_mem_nhds hδ)).and (hf2.eventually (gt_mem_nhds hδ)))
  have e3 := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    (((hf1.sqrt.const_mul (|K| + 1)).eventually (gt_mem_nhds hK0)).and
      ((hf2.sqrt.const_mul (|K| + 1)).eventually (gt_mem_nhds hK0)))
  obtain ⟨p, ⟨hp0, hp4⟩, ⟨hl1, hl2⟩, hl3, hl4⟩ := (e1.and (e2.and e3)).exists
  have hp1 : p < 1 := by linarith
  have hlp : log p < 0 := Real.log_neg hp0 hp1
  set b := √(-8 * log p)
  have hb2 : b ^ 2 = -8 * log p := Real.sq_sqrt (by linarith)
  have hbp : exp (-(b ^ 2 / 8)) ≤ p := by
    have e : -(b ^ 2 / 8) = log p := by rw [hb2]; ring
    rw [e, exp_log hp0]
  have hpb : p * (b ^ 2 / 2) = 4 * negMulLog p := by
    rw [hb2, Real.negMulLog]
    ring
  have hm : ∀ i, 0 < ![1 - p, p] i := by
    intro i
    fin_cases i <;> simp <;> linarith
  have hm1 : ∑ i, ![1 - p, p] i = 1 := by simp [Fin.sum_univ_two]
  obtain ⟨Ω, _, P, _, B, G, hB, hG, hBs, hGl, hind⟩ := exists_label_law hm hm1 1
  have hBm : ∀ i, P.real (B ⁻¹' {i}) = ![1 - p, p] i := fun i ↦ by
    rw [measureReal_def, hBs i, ENNReal.toReal_ofReal (hm i).le]
  obtain ⟨hJf, hJr⟩ := rare_klDiv_le (b := b) hB hG hGl hind hBm hp0 hp1
  obtain ⟨hR, hC⟩ := rare_recovery_bounds hB hG hGl hind hBm hp0 hp4.le hbp
  set x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, b • EuclideanSpace.single 0 1] with hx
  have hX : Measurable fun ω ↦ x (B ω) := (Measurable.of_discrete (f := x)).comp hB
  have hV : Measurable fun ω ↦ if B ω = 1 then (1 : ℝ) else 0 :=
    (Measurable.of_discrete (f := fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)).comp hB
  have hV1 : ∀ ω, |(if B ω = 1 then (1 : ℝ) else 0)| ≤ 1 := fun ω ↦ by
    split_ifs <;> norm_num
  have hind' : IndepFun G (fun ω ↦ (x (B ω), if B ω = 1 then (1 : ℝ) else 0)) P :=
    hind.comp measurable_id (Measurable.of_discrete
      (f := fun i : Fin 2 ↦ (x i, if i = 1 then (1 : ℝ) else 0)))
  have hC0 : 0 ≤ covarianceHSNorm P (fun ω ↦ if B ω = 1 then (1 : ℝ) else 0) :=
    Real.sqrt_nonneg _
  have hs1 : 0 ≤ -log (1 - p) := by
    have := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith)
    linarith
  have hs2 : 0 ≤ 4 * negMulLog p := by
    rw [← hpb]
    exact mul_nonneg hp0.le (by positivity)
  rw [hpb] at hJf
  refine ⟨Ω, inferInstance, P, inferInstance, fun ω ↦ x (B ω), G,
    fun ω ↦ if B ω = 1 then (1 : ℝ) else 0, hX, hG, hV, hV1, hGl, hind',
    hJr.trans (ENNReal.ofReal_le_ofReal hl1.le), hJf.trans (ENNReal.ofReal_le_ofReal hl2.le),
    mul_lt_of_bounds hC0 hC hp0 (ENNReal.toReal_le_of_le_ofReal hs1 hJr) hl3 hR,
    mul_lt_of_bounds hC0 hC hp0 (ENNReal.toReal_le_of_le_ofReal hs2 hJf) hl4 hR⟩

end P0047
