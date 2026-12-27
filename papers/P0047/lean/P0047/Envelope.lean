module

public import P0047.Theorems
public import P0047.Limit

public section

namespace P0047

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set B0142
open scoped Topology ENNReal RealInnerProductSpace

theorem covarianceHSNorm_le_one {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {V : Ω → H} (hV : StronglyMeasurable V) (hV1 : ∀ ω, ‖V ω‖ ≤ 1) :
    covarianceHSNorm P V ≤ 1 := by
  unfold covarianceHSNorm
  have hA : ∫ ω, ‖V ω - ∫ x, V x ∂P‖ ^ 2 ∂P ≤ 1 := by
    refine (integral_norm_sub_integral_sq_le hV.aestronglyMeasurable hV1).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
      (ae_of_all _ fun ω ↦ pow_le_one₀ (norm_nonneg _) (hV1 ω))).trans ?_
    simp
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
    _ ≤ 1 := hA

theorem shift_limits {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V G : Ω → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    (hG : Measurable G) (hV1 : ∀ ω, ‖V ω‖ ≤ 1)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G V P) :
    Tendsto (fun t : ℝ ↦ varianceCondExp P V (fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω) /
      t ^ 2) (𝓝[>] 0) (𝓝 (covarianceHSNorm P V ^ 2)) ∧
    Tendsto (fun t : ℝ ↦ (klDiv (P.map fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal / t ^ 4) (𝓝[>] 0)
      (𝓝 (covarianceHSNorm P V ^ 2 / 4)) ∧
    Tendsto (fun t : ℝ ↦ (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (P.map fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω)).toReal / t ^ 4) (𝓝[>] 0)
      (𝓝 (covarianceHSNorm P V ^ 2 / 4)) := by
  have hW : Measurable fun ω ↦ V ω - ∫ x, V x ∂P := hV.sub_const _
  have hc1 : ‖∫ x, V x ∂P‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 1) (ae_of_all _ hV1)
    rwa [probReal_univ, mul_one] at this
  have hb : ∀ ω, ‖V ω - ∫ x, V x ∂P‖ ≤ 2 := fun ω ↦
    (norm_sub_le _ _).trans (by linarith [hV1 ω])
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable 1 (ae_of_all _ hV1)
  have h0 : ∫ ω, (V ω - ∫ x, V x ∂P) ∂P = 0 := by
    rw [integral_sub hVi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hσ2 : covarianceHSNorm P V ^ 2 =
      ∫ ω, ∫ ω', ⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫ ^ 2 ∂P ∂P := by
    rw [covarianceHSNorm, Real.sq_sqrt (integral_nonneg fun ω ↦
      integral_nonneg fun ω' ↦ sq_nonneg _)]
  have hR : Tendsto (fun t : ℝ ↦ varianceCondExp P V (fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω) /
      t ^ 2) (𝓝[>] 0) (𝓝 (covarianceHSNorm P V ^ 2)) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
      tendsto_integral_sq_div (P := P) hW hb h0 (e := EuclideanSpace.basisFun (Fin d) ℝ j)
        (le_of_eq ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j))
    rw [sum_integral_sq_eq hW hb, ← hσ2] at hsum
    refine Tendsto.congr (fun t ↦ ?_) hsum
    rw [varianceCondExp_shift_eq hV hV1 hG hGlaw hind t, Finset.sum_div]
  have hψf := tendsto_integral_div_pow_four (P := P) measurable_klFun
    (fun s hs ↦ ⟨klFun_nonneg (by linarith),
      (klFun_le_sq (by linarith)).trans (by nlinarith [sq_nonneg (s - 1)])⟩)
    (fun s hs ↦ abs_klFun_sub_le hs) hW hb h0
  have hψr := tendsto_integral_div_pow_four (P := P) (ψ := fun s ↦ s - 1 - log s)
    ((measurable_id.sub_const 1).sub measurable_log)
    (fun s hs ↦ ⟨by
      have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
      linarith, sub_one_sub_log_le_sq hs⟩)
    (fun s hs ↦ (abs_sub_one_sub_log_sub_le hs).trans
      (by nlinarith [pow_nonneg (abs_nonneg (s - 1)) 3])) hW hb h0
  simp only at hψr
  rw [integral_quadratic_sq_eq hW hb, ← hσ2] at hψf hψr
  refine ⟨hR, Tendsto.congr (fun t ↦ ?_) hψf, Tendsto.congr (fun t ↦ ?_) hψr⟩
  · rw [(toReal_klDiv_shift_eq hV hG hGlaw hind t).1]
  · rw [(toReal_klDiv_shift_eq hV hG hGlaw hind t).2]

theorem exists_signed_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V G : Ω → EuclideanSpace ℝ (Fin 1)), Measurable V ∧ Measurable G ∧
      (∀ ω, ‖V ω‖ ≤ 1) ∧ P.map G = stdGaussian (EuclideanSpace ℝ (Fin 1)) ∧
      IndepFun G V P ∧ covarianceHSNorm P V = 1 := by
  obtain ⟨Ω, _, P, _, B, G, hB, hG, hB0, hGl, hind⟩ := exists_uniform_label_gaussian
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
  set v : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e, -e] with hv
  have hvn : ∀ b, ‖v b‖ = 1 := by
    intro b
    fin_cases b <;> simp [hv, he]
  have hvi : ∀ a b, ⟪v a, v b⟫ ^ 2 = 1 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hv, he]
  have hpre : B ⁻¹' {1} = (B ⁻¹' {0})ᶜ := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
    generalize B ω = b
    fin_cases b <;> decide
  have hr0 : P.real (B ⁻¹' {0}) = 2⁻¹ := by
    rw [measureReal_def, hB0, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hr1 : P.real (B ⁻¹' {1}) = 2⁻¹ := by
    rw [hpre, probReal_compl_eq_one_sub (hB (measurableSet_singleton 0)), hr0]
    norm_num
  have hVm : Measurable fun ω ↦ v (B ω) := Measurable.of_discrete.comp hB
  have hmean : ∫ ω, v (B ω) ∂P = 0 := by
    rw [integral_comp_label hB v, Fin.sum_univ_two, hr0, hr1]
    simp [hv]
  refine ⟨Ω, inferInstance, P, inferInstance, fun ω ↦ v (B ω), G, hVm, hG,
    fun ω ↦ (hvn _).le, hGl, hind.comp measurable_id (Measurable.of_discrete (f := v)), ?_⟩
  unfold covarianceHSNorm
  rw [hmean]
  simp only [sub_zero, hvi]
  simp

def recoveryValues (budget : ℝ≥0∞ → ℝ≥0∞ → ℝ → Prop) (ε : ℝ) : Set ℝ :=
  {r | ∃ (d : ℕ) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (_ : MeasurableSpace H) (_ : BorelSpace H) (Ω : Type)
    (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X G : Ω → EuclideanSpace ℝ (Fin d)) (V : Ω → H), Measurable X ∧ Measurable G ∧
    StronglyMeasurable V ∧ (∀ ω, ‖V ω‖ ≤ 1) ∧
    P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧ IndepFun G (fun ω ↦ (X ω, V ω)) P ∧
    budget (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map (X + G)))
      (klDiv (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) ε ∧
    r = varianceCondExp P V (X + G)}

theorem le_two_add_mul_sqrt {R J C ε η : ℝ} (hη : 0 < η) (h : R ≤ 2 * √J * C + η * √J)
    (hC : C ≤ 1) (hJ : J ≤ ε) : R ≤ (2 + η) * √ε := by
  have h1 : √J ≤ √ε := Real.sqrt_le_sqrt hJ
  have h2 : 0 ≤ √J := Real.sqrt_nonneg J
  nlinarith

theorem recoveryValues_upper {budget : ℝ≥0∞ → ℝ≥0∞ → ℝ → Prop}
    (hb1 : ∀ a b ε, budget a b ε → a ≤ ENNReal.ofReal ε ∨ b ≤ ENNReal.ofReal ε)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ r ∈ recoveryValues budget ε, r ≤ (2 + η) * √ε := by
  obtain ⟨δ, hδ, h⟩ := thm_sharp.1 η hη
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
  rintro r ⟨d, H, _, _, _, _, _, Ω, _, P, _, X, G, V, hX, hG, hV, hV1, hGl, hind, hbud, rfl⟩
  have hC := covarianceHSNorm_le_one (P := P) hV hV1
  rcases hb1 _ _ _ hbud with hk | hk
  · have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
    have hJε := ENNReal.toReal_le_of_le_ofReal hε.1.le hk
    exact le_two_add_mul_sqrt hη (h d H Ω P X G V hX hG hV hV1 hGl hind _ ENNReal.toReal_nonneg
      (hJε.trans hε.2) (Or.inl (ENNReal.ofReal_toReal hne).symm)) hC hJε
  · have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
    have hJε := ENNReal.toReal_le_of_le_ofReal hε.1.le hk
    exact le_two_add_mul_sqrt hη (h d H Ω P X G V hX hG hV hV1 hGl hind _ ENNReal.toReal_nonneg
      (hJε.trans hε.2) (Or.inr (ENNReal.ofReal_toReal hne).symm)) hC hJε

theorem recoveryValues_lower {budget : ℝ≥0∞ → ℝ≥0∞ → ℝ → Prop}
    (hb2 : ∀ a b ε, a ≤ ENNReal.ofReal ε → b ≤ ENNReal.ofReal ε → budget a b ε)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ r ∈ recoveryValues budget ε, (2 - η) * √ε < r := by
  obtain ⟨Ω, _, P, _, V, G, hV, hG, hV1, hGl, hind, hC⟩ := exists_signed_model
  obtain ⟨hR, hJf, hJr⟩ := shift_limits hV hG hV1 hGl hind
  rw [hC, one_pow] at hR hJf hJr
  set c := ∫ x, V x ∂P
  set s : ℝ := 2 - η / 2 with hsdef
  have hs : 0 < s := by linarith [hsdef]
  have hsη : 2 - η < s := by linarith [hsdef]
  have hs4 : s ^ 2 < 4 := by nlinarith [hsdef]
  have hτ : Tendsto (fun ε : ℝ ↦ √(s * √ε)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 := ((continuous_sqrt.tendsto 0).const_mul s).sqrt
      simp only [Real.sqrt_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.sqrt_pos.2 (mul_pos hs (Real.sqrt_pos.2 hε))
  have hq : (1 : ℝ) / 4 < 1 / s ^ 2 := one_div_lt_one_div_of_lt (pow_pos hs 2) hs4
  have e1 := hτ.eventually (hR.eventually (lt_mem_nhds ((div_lt_one hs).2 hsη)))
  have e2 := hτ.eventually (hJf.eventually (gt_mem_nhds hq))
  have e3 := hτ.eventually (hJr.eventually (gt_mem_nhds hq))
  have e4 := hτ.eventually (hJf.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have e5 := hτ.eventually (hJr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  filter_upwards [e1, e2, e3, e4, e5, self_mem_nhdsWithin] with ε h1 h2 h3 h4 h5 hε
  beta_reduce at h1 h2 h3 h4 h5
  have hε0 : 0 < ε := hε
  set t := √(s * √ε)
  have ht2 : t ^ 2 = s * √ε := Real.sq_sqrt (mul_pos hs (Real.sqrt_pos.2 hε0)).le
  have ht4 : t ^ 4 = s ^ 2 * ε := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, mul_pow, Real.sq_sqrt hε0.le]
  have ht2pos : 0 < t ^ 2 := by
    rw [ht2]
    exact mul_pos hs (Real.sqrt_pos.2 hε0)
  have ht4pos : 0 < t ^ 4 := by
    rw [ht4]
    exact mul_pos (pow_pos hs 2) hε0
  have hcancel : 1 / s ^ 2 * (s ^ 2 * ε) = ε := by
    rw [← mul_assoc, one_div_mul_cancel (pow_pos hs 2).ne', one_mul]
  have hfin : ∀ k : ℝ≥0∞, 0 < k.toReal / t ^ 4 → k.toReal / t ^ 4 < 1 / s ^ 2 →
      k ≤ ENNReal.ofReal ε := by
    intro k hk0 hk1
    have hpos := (div_pos_iff_of_pos_right ht4pos).1 hk0
    have hne : k ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hpos).2.ne
    have hlt := (div_lt_iff₀ ht4pos).1 hk1
    rw [ht4, hcancel] at hlt
    exact (ENNReal.le_ofReal_iff_toReal_le hne hε0.le).2 hlt.le
  have hind' : IndepFun G (fun ω ↦ (t • (V ω - c), V ω)) P :=
    hind.comp measurable_id (((measurable_id.sub_const c).const_smul t).prodMk measurable_id)
  have hXm : Measurable fun ω ↦ t • (V ω - c) := (hV.sub_const c).const_smul t
  refine ⟨_, ⟨1, EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Ω, inferInstance, P, inferInstance, fun ω ↦ t • (V ω - c), G,
    V, hXm, hG, hV.stronglyMeasurable, hV1, hGl, hind', hb2 _ _ _ (hfin _ h5 h3) (hfin _ h4 h2),
    rfl⟩, ?_⟩
  have hlt := (lt_div_iff₀ ht2pos).1 h1
  have he : (2 - η) / s * t ^ 2 = (2 - η) * √ε := by
    rw [ht2]
    calc (2 - η) / s * (s * √ε) = (2 - η) * √ε * (s / s) := by ring
      _ = (2 - η) * √ε := by rw [div_self hs.ne', mul_one]
  rw [he] at hlt
  exact hlt

theorem recoveryValues_bounds {budget : ℝ≥0∞ → ℝ≥0∞ → ℝ → Prop}
    (hb1 : ∀ a b ε, budget a b ε → a ≤ ENNReal.ofReal ε ∨ b ≤ ENNReal.ofReal ε)
    (hb2 : ∀ a b ε, a ≤ ENNReal.ofReal ε → b ≤ ENNReal.ofReal ε → budget a b ε)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ ε in 𝓝[>] 0, (2 - η) * √ε ≤ sSup (recoveryValues budget ε) ∧
      sSup (recoveryValues budget ε) ≤ (2 + η) * √ε := by
  filter_upwards [recoveryValues_upper hb1 hη, recoveryValues_lower hb2 hη hη1] with ε hu hl
  obtain ⟨r, hr, hlt⟩ := hl
  exact ⟨hlt.le.trans (le_csSup ⟨_, hu⟩ hr), csSup_le ⟨r, hr⟩ hu⟩

theorem cor_recovery_envelope {budget : ℝ≥0∞ → ℝ≥0∞ → ℝ → Prop}
    (hb1 : ∀ a b ε, budget a b ε → a ≤ ENNReal.ofReal ε ∨ b ≤ ENNReal.ofReal ε)
    (hb2 : ∀ a b ε, a ≤ ENNReal.ofReal ε → b ≤ ENNReal.ofReal ε → budget a b ε) :
    Tendsto (fun ε ↦ sSup (recoveryValues budget ε) / √ε) (𝓝[>] 0) (𝓝 2) := by
  have h : Tendsto (fun ε ↦ sSup (recoveryValues budget ε) / √ε / 2) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_one_of_bounds fun η hη hη1 ↦ ?_
    filter_upwards [recoveryValues_bounds hb1 hb2 hη hη1, self_mem_nhdsWithin] with ε hb hε
    obtain ⟨h1, h2⟩ := hb
    have hs : 0 < √ε := Real.sqrt_pos.2 hε
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hs]
      nlinarith
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hs]
      nlinarith
  have h2 := h.const_mul 2
  rw [mul_one] at h2
  exact h2.congr fun ε ↦ by ring

theorem cor_recovery_envelope_conventions :
    Tendsto (fun ε ↦ sSup (recoveryValues (fun a _ ε ↦ a ≤ ENNReal.ofReal ε) ε) / √ε)
      (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun ε ↦ sSup (recoveryValues (fun _ b ε ↦ b ≤ ENNReal.ofReal ε) ε) / √ε)
      (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun ε ↦ sSup (recoveryValues
      (fun a b ε ↦ a ≤ ENNReal.ofReal ε ∨ b ≤ ENNReal.ofReal ε) ε) / √ε) (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun ε ↦ sSup (recoveryValues
      (fun a b ε ↦ a ≤ ENNReal.ofReal ε ∧ b ≤ ENNReal.ofReal ε) ε) / √ε) (𝓝[>] 0) (𝓝 2) :=
  ⟨cor_recovery_envelope (fun _ _ _ h ↦ Or.inl h) (fun _ _ _ h _ ↦ h),
    cor_recovery_envelope (fun _ _ _ h ↦ Or.inr h) (fun _ _ _ _ h ↦ h),
    cor_recovery_envelope (fun _ _ _ h ↦ h) (fun _ _ _ h _ ↦ Or.inl h),
    cor_recovery_envelope (fun _ _ _ h ↦ Or.inl h.1) (fun _ _ _ h h' ↦ ⟨h, h'⟩)⟩

end P0047
