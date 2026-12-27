module

public import P0040.Families

@[expose] public section

namespace P0040

open B0122 B0122.Statements Filter Topology

noncomputable def angleBound (η : ℝ) : ℝ :=
  Real.sqrt (3 / 4 * (swapRatio η ^ 2) ^ 2 / (1 - swapRatio η ^ 2 + (swapRatio η ^ 2) ^ 2))

theorem qubitsPerSite_eq_angleBound (η : ℝ) :
    qubitsPerSite η = 2 * (⌊Real.pi / angleBound η⌋₊ + 1) :=
  qubitsPerSite_eq η

theorem denom_pos (r : ℝ) : 0 < 1 - r + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]

theorem ratio_mono {r r' : ℝ} (h0 : 0 ≤ r) (h : r ≤ r') (h1 : r' ≤ 1) :
    3 / 4 * r ^ 2 / (1 - r + r ^ 2) ≤ 3 / 4 * r' ^ 2 / (1 - r' + r' ^ 2) := by
  rw [div_le_div_iff₀ (denom_pos r) (denom_pos r')]
  have hP : 0 ≤ (r' - r) * (r + r' * (1 - r)) :=
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 (mul_nonneg (h0.trans h) (by linarith)))
  nlinarith

theorem angleBound_pos {η : ℝ} (hη : 0 < η) : 0 < angleBound η := by
  have hq := swapRatio_pos hη
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (pow_pos (pow_pos hq 2) 2))
    (denom_pos _))

theorem angleBound_lt_one {η : ℝ} (hη : 0 < η) : angleBound η < 1 := by
  have hq := swapRatio_pos hη
  have hq1 := swapRatio_lt_one η
  have hr : swapRatio η ^ 2 < 1 := by nlinarith
  unfold angleBound
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (denom_pos _)]
  nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 - swapRatio η ^ 2 / 2) 2]

theorem cor_qubitsPerSite_ge {η : ℝ} (hη : 0 < η) : 8 ≤ qubitsPerSite η := by
  rw [qubitsPerSite_eq_angleBound]
  have hθ := angleBound_pos hη
  have h1 := angleBound_lt_one hη
  have h3 : 3 ≤ ⌊Real.pi / angleBound η⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, le_div_iff₀ hθ]
    linarith [Real.pi_gt_three]
  omega

theorem cor_qubitsPerSite_antitone {η η' : ℝ} (hη : 0 < η) (h : η ≤ η') :
    qubitsPerSite η' ≤ qubitsPerSite η := by
  rw [qubitsPerSite_eq_angleBound, qubitsPerSite_eq_angleBound]
  have hθ := angleBound_pos hη
  have hle : angleBound η ≤ angleBound η' := by
    unfold angleBound
    apply Real.sqrt_le_sqrt
    have hq := swapRatio_pos hη
    have hq' := swapRatio_mono h
    have hq1 := swapRatio_lt_one η'
    exact ratio_mono (by positivity) (pow_le_pow_left₀ hq.le hq' 2) (by nlinarith)
  have := Nat.floor_le_floor (div_le_div_of_nonneg_left Real.pi_pos.le hθ hle)
  omega

theorem swapRatio_three : swapRatio 3 = 13 / 14 := by
  unfold swapRatio
  have h : (3 : ℝ) ^ ((3 : ℕ) : ℝ) = 3 ^ 3 := Real.rpow_natCast 3 3
  simp only [Nat.cast_ofNat] at h
  rw [Real.rpow_neg (by norm_num), h]
  norm_num

theorem angleBound_three : Real.pi / 4 < angleBound 3 := by
  unfold angleBound
  rw [swapRatio_three, Real.lt_sqrt (by positivity)]
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  calc (Real.pi / 4) ^ 2 < (3.15 / 4) ^ 2 := by nlinarith
    _ < _ := by norm_num

theorem cor_qubitsPerSite_eq_eight {η : ℝ} (h : 3 ≤ η) : qubitsPerSite η = 8 := by
  have h8 := cor_qubitsPerSite_ge (by linarith : (0 : ℝ) < η)
  have hm := cor_qubitsPerSite_antitone (by norm_num : (0 : ℝ) < 3) h
  have h3 : qubitsPerSite 3 ≤ 8 := by
    rw [qubitsPerSite_eq_angleBound]
    have hθ := angleBound_pos (by norm_num : (0 : ℝ) < 3)
    have hb := angleBound_three
    have hf : ⌊Real.pi / angleBound 3⌋₊ < 4 := by
      rw [Nat.floor_lt (div_nonneg Real.pi_pos.le hθ.le), div_lt_iff₀ hθ]
      push_cast
      linarith
    omega
  omega

theorem three_rpow_neg_eq (t : ℝ) : (3 : ℝ) ^ (-t) = Real.exp (Real.log 3 * -t) :=
  Real.rpow_def_of_pos (by norm_num) _

theorem tendsto_swapRatio_div :
    Tendsto (fun η : ℝ => swapRatio η / η) (𝓝[>] 0) (𝓝 (Real.log 3 / 2)) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (Real.log 3 * -t)) (-Real.log 3) 0 :=
    (((hasDerivAt_id (0 : ℝ)).neg.const_mul (Real.log 3)).exp).congr_deriv (by simp)
  have hs := hd.tendsto_slope_zero_right
  have hc : Tendsto (fun t : ℝ => Real.exp (Real.log 3 * -t)) (𝓝[>] 0) (𝓝 1) := by
    have h := hd.continuousAt.tendsto
    simp only [neg_zero, mul_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim := hs.neg.div (hc.const_add 1) (by norm_num)
  have e : ∀ η : ℝ, -(η⁻¹ • (Real.exp (Real.log 3 * -(0 + η)) - Real.exp (Real.log 3 * -0))) /
      (1 + Real.exp (Real.log 3 * -η)) = swapRatio η / η := fun η => by
    rw [swapRatio, three_rpow_neg_eq, zero_add, neg_zero, mul_zero, Real.exp_zero, smul_eq_mul]
    ring
  rw [show Real.log 3 / 2 = -(-Real.log 3) / (1 + 1) by ring]
  exact hlim.congr e

theorem angleBound_div_eq (η : ℝ) : angleBound η / η ^ 2 =
    Real.sqrt (3 / 4 * (swapRatio η / η) ^ 4 /
      (1 - swapRatio η ^ 2 + (swapRatio η ^ 2) ^ 2)) := by
  have hη2 : η ^ 2 = Real.sqrt ((η ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg η)).symm
  rw [angleBound, hη2, ← Real.sqrt_div' _ (sq_nonneg _), div_pow]
  congr 1
  ring

theorem tendsto_angleBound_div :
    Tendsto (fun η : ℝ => angleBound η / η ^ 2) (𝓝[>] 0)
      (𝓝 (Real.sqrt (3 / 4 * (Real.log 3 / 2) ^ 4))) := by
  have h1 := tendsto_swapRatio_div
  have hq : Tendsto swapRatio (𝓝[>] 0) (𝓝 0) := by
    have h := h1.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [id_eq, div_mul_cancel₀ _ (ne_of_gt hη)]
  have hD : Tendsto (fun η => 1 - swapRatio η ^ 2 + (swapRatio η ^ 2) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h := ((hq.pow 2).const_sub 1).add ((hq.pow 2).pow 2)
    have e : (1 : ℝ) - 0 ^ 2 + (0 ^ 2) ^ 2 = 1 := by norm_num
    rwa [e] at h
  have h2 := (((h1.pow 4).const_mul (3 / 4)).div hD one_ne_zero).sqrt
  rw [div_one] at h2
  exact h2.congr' (Eventually.of_forall fun η => (angleBound_div_eq η).symm)

theorem limit_constant :
    2 * Real.pi * (Real.sqrt (3 / 4 * (Real.log 3 / 2) ^ 4))⁻¹ =
      16 * Real.pi / (Real.sqrt 3 * Real.log 3 ^ 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e : 3 / 4 * (Real.log 3 / 2) ^ 4 = (Real.sqrt 3 / 2 * (Real.log 3 / 2) ^ 2) ^ 2 := by
    linear_combination (-(1 / 4) * (Real.log 3 / 2) ^ 4) * h3
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem cor_qubitsPerSite_asymptotic :
    Tendsto (fun η : ℝ => η ^ 2 * (qubitsPerSite η : ℝ)) (𝓝[>] 0)
      (𝓝 (16 * Real.pi / (Real.sqrt 3 * Real.log 3 ^ 2))) := by
  set c := Real.sqrt (3 / 4 * (Real.log 3 / 2) ^ 4)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hlow : Tendsto (fun η : ℝ => 2 * Real.pi * (angleBound η / η ^ 2)⁻¹) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * c⁻¹)) :=
    (tendsto_angleBound_div.inv₀ hc.ne').const_mul _
  have hsq : Tendsto (fun η : ℝ => 2 * η ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc2 : Continuous (fun η : ℝ => 2 * η ^ 2) := by fun_prop
    exact (hc2.tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
  have hup := hlow.add hsq
  rw [add_zero] at hup
  rw [← limit_constant]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : (0 : ℝ) < η := hη
    have hθ := angleBound_pos hη0
    have hx : 0 ≤ Real.pi / angleBound η := div_nonneg Real.pi_pos.le hθ.le
    have hfl := Nat.lt_floor_add_one (Real.pi / angleBound η)
    rw [qubitsPerSite_eq_angleBound, inv_div]
    push_cast
    have e : 2 * Real.pi * (η ^ 2 / angleBound η) = 2 * η ^ 2 * (Real.pi / angleBound η) := by
      ring
    rw [e]
    have h2 : 0 ≤ 2 * η ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hfl.le h2]
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : (0 : ℝ) < η := hη
    have hθ := angleBound_pos hη0
    have hx : 0 ≤ Real.pi / angleBound η := div_nonneg Real.pi_pos.le hθ.le
    have hfl := Nat.floor_le hx
    rw [qubitsPerSite_eq_angleBound, inv_div]
    push_cast
    have e : 2 * Real.pi * (η ^ 2 / angleBound η) = 2 * η ^ 2 * (Real.pi / angleBound η) := by
      ring
    rw [e]
    have h2 : 0 ≤ 2 * η ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hfl h2]

theorem three_rpow_ge_twentyfour : (24 : ℝ) ≤ (3 : ℝ) ^ ((29 : ℝ) / 10) := by
  have hy : ((3 : ℝ) ^ ((29 : ℝ) / 10)) ^ (10 : ℕ) = (3 : ℝ) ^ (29 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((29 : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num)]
    have e : (29 : ℝ) / 10 * ((10 : ℕ) : ℝ) = ((29 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
  have hpos : 0 < (3 : ℝ) ^ ((29 : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  by_contra h
  have h' := not_le.mp h
  have h10 := pow_lt_pow_left₀ h' hpos.le (by norm_num : (10 : ℕ) ≠ 0)
  rw [hy] at h10
  norm_num at h10

theorem swapRatio_ge_of_ge {η : ℝ} (h : 29 / 10 ≤ η) : 23 / 25 ≤ swapRatio η := by
  refine le_trans ?_ (swapRatio_mono h)
  unfold swapRatio
  rw [Real.rpow_neg (by norm_num)]
  have hpos : 0 < (3 : ℝ) ^ ((29 : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have h24 := three_rpow_ge_twentyfour
  have hi : ((3 : ℝ) ^ ((29 : ℝ) / 10))⁻¹ ≤ 1 / 24 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h24
  have hi0 : 0 < ((3 : ℝ) ^ ((29 : ℝ) / 10))⁻¹ := inv_pos.mpr hpos
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem angleBound_twentynine : Real.pi / 4 < angleBound (29 / 10) := by
  unfold angleBound
  have hq := swapRatio_ge_of_ge (le_refl (29 / 10 : ℝ))
  have hq1 := swapRatio_lt_one (29 / 10)
  have hm := ratio_mono (r := (23 / 25) ^ 2) (r' := swapRatio (29 / 10) ^ 2) (by positivity)
    (pow_le_pow_left₀ (by norm_num) hq 2) (by nlinarith)
  rw [Real.lt_sqrt (by positivity)]
  have h := Real.pi_lt_d4
  have h0 := Real.pi_pos
  calc (Real.pi / 4) ^ 2 < (3.1416 / 4) ^ 2 := by nlinarith
    _ < 3 / 4 * ((23 / 25 : ℝ) ^ 2) ^ 2 / (1 - (23 / 25) ^ 2 + ((23 / 25) ^ 2) ^ 2) := by
        norm_num
    _ ≤ _ := hm

theorem cor_qubitsPerSite_eq_eight_of_ge {η : ℝ} (h : 29 / 10 ≤ η) : qubitsPerSite η = 8 := by
  have h8 := cor_qubitsPerSite_ge (by linarith : (0 : ℝ) < η)
  have hm := cor_qubitsPerSite_antitone (by norm_num : (0 : ℝ) < 29 / 10) h
  have h3 : qubitsPerSite (29 / 10) ≤ 8 := by
    rw [qubitsPerSite_eq_angleBound]
    have hθ := angleBound_pos (by norm_num : (0 : ℝ) < 29 / 10)
    have hb := angleBound_twentynine
    have hf : ⌊Real.pi / angleBound (29 / 10)⌋₊ < 4 := by
      rw [Nat.floor_lt (div_nonneg Real.pi_pos.le hθ.le), div_lt_iff₀ hθ]
      push_cast
      linarith
    omega
  omega

noncomputable def minimalArgument (η : ℝ) : ℝ :=
  Real.arctan (Real.sqrt 3 * swapRatio η ^ 2 / (2 - swapRatio η ^ 2))

theorem swapRatio_eq_tanh (t : ℝ) : swapRatio t = Real.tanh (t * Real.log 3 / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  unfold swapRatio
  have he : Real.exp (Real.log 3 * -t) =
      Real.exp (-(t * Real.log 3 / 2)) * Real.exp (-(t * Real.log 3 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm : Real.exp (t * Real.log 3 / 2) * Real.exp (-(t * Real.log 3 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [three_rpow_neg_eq, he, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-Real.exp (-(t * Real.log 3 / 2))) * hm

theorem arg_one_add_mul_eq_arctan {r : ℝ} (h1 : r < 2) :
    Complex.arg (1 + primitiveCubeRoot * (r : ℂ)) =
      Real.arctan (Real.sqrt 3 * r / (2 - r)) := by
  have hre : 0 < (1 + primitiveCubeRoot * (r : ℂ)).re := by rw [re_one_add_mul]; linarith
  have habs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have h := Real.arctan_tan (neg_lt_of_abs_lt habs) (lt_of_abs_lt habs)
  rw [Complex.tan_arg, re_one_add_mul, im_one_add_mul] at h
  rw [← h]
  congr 1
  rw [div_eq_div_iff (by linarith : (0 : ℝ) < 1 - r / 2).ne' (by linarith : (0 : ℝ) < 2 - r).ne']
  ring

theorem arg_cubeRootOverlap_eq_arctan {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Complex.arg (cubeRootOverlap a b) = Real.arctan (Real.sqrt 3 * (swapRatio a * swapRatio b) /
      (2 - swapRatio a * swapRatio b)) := by
  have hc : 0 < identityCoeff a * identityCoeff b :=
    mul_pos (identityCoeff_pos a) (identityCoeff_pos b)
  have h1 := swapRatio_pos ha
  have h2 := swapRatio_pos hb
  have h3 := swapRatio_lt_one a
  have h4 := swapRatio_lt_one b
  rw [cubeRootOverlap_eq, Complex.arg_real_mul _ hc]
  exact arg_one_add_mul_eq_arctan (by nlinarith)

theorem cor_minimal_argument {η a b : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b) :
    minimalArgument η ≤ Complex.arg (cubeRootOverlap a b) ∧
      Complex.arg (cubeRootOverlap η η) = minimalArgument η := by
  have ha0 : 0 < a := hη.trans_le ha
  have hb0 : 0 < b := hη.trans_le hb
  have hη0 := swapRatio_pos hη
  have hra := swapRatio_mono ha
  have hrb := swapRatio_mono hb
  have h3 := swapRatio_lt_one a
  have h4 := swapRatio_lt_one b
  have h5 := swapRatio_lt_one η
  have hr₀r : swapRatio η ^ 2 ≤ swapRatio a * swapRatio b := by
    rw [sq]
    exact mul_le_mul hra hrb hη0.le (by linarith)
  have hr1 : swapRatio a * swapRatio b < 1 := by nlinarith
  constructor
  · rw [arg_cubeRootOverlap_eq_arctan ha0 hb0, minimalArgument]
    apply Real.arctan_strictMono.monotone
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hr₀r (Real.sqrt_nonneg 3)]
  · rw [arg_cubeRootOverlap_eq_arctan hη hη, minimalArgument, sq]

theorem minimalArgument_pos {η : ℝ} (hη : 0 < η) : 0 < minimalArgument η := by
  have h1 := swapRatio_pos hη
  have h2 := swapRatio_lt_one η
  have hx : 0 < Real.sqrt 3 * swapRatio η ^ 2 / (2 - swapRatio η ^ 2) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos h1 2)) (by nlinarith)
  have h := Real.arctan_strictMono hx
  rwa [Real.arctan_zero] at h

theorem minimal_hypothesis {η : ℝ} (hη : 0 < η) (a b : ℝ) (ha : η ≤ a) (hb : η ≤ b) :
    Real.pi < ((⌊Real.pi / minimalArgument η⌋₊ + 1 : ℕ) : ℝ) *
      Complex.arg (cubeRootOverlap a b) := by
  have hθ := minimalArgument_pos hη
  have h1 := (cor_minimal_argument hη ha hb).1
  have h2 : Real.pi / minimalArgument η < ((⌊Real.pi / minimalArgument η⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have h3 : Real.pi < ((⌊Real.pi / minimalArgument η⌋₊ + 1 : ℕ) : ℝ) * minimalArgument η := by
    rwa [div_lt_iff₀ hθ] at h2
  have h4 := mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg (⌊Real.pi / minimalArgument η⌋₊ + 1) : (0 : ℝ) ≤ _)
  linarith

theorem thm_phase_approximation_minimal (η : ℝ) (hη : 0 < η) (f : ℝ × ℝ → ℂ)
    (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site,
      Configuration (2 * (⌊Real.pi / minimalArgument η⌋₊ + 1)) Λ → ℂ,
      PhaseFamilies (2 * (⌊Real.pi / minimalArgument η⌋₊ + 1)) η f Ref Ψ :=
  thm_general η hη _ (Nat.le_add_left 1 _) (minimal_hypothesis hη) f hf hf1

theorem sin_arg_one_add_mul_sq (r : ℝ) :
    Real.sin (Complex.arg (1 + primitiveCubeRoot * (r : ℂ))) ^ 2 =
      3 / 4 * r ^ 2 / (1 - r + r ^ 2) := by
  rw [Complex.sin_arg, div_pow, norm_sq_one_add_mul, im_one_add_mul, mul_pow, div_pow,
    Real.sq_sqrt (by norm_num)]
  ring

theorem arg_one_add_mul_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    0 ≤ Complex.arg (1 + primitiveCubeRoot * (r : ℂ)) ∧
      Complex.arg (1 + primitiveCubeRoot * (r : ℂ)) ≤ Real.pi / 2 ∧
      0 ≤ Real.sin (Complex.arg (1 + primitiveCubeRoot * (r : ℂ))) := by
  have hre : 0 ≤ (1 + primitiveCubeRoot * (r : ℂ)).re := by rw [re_one_add_mul]; linarith
  have him : 0 ≤ (1 + primitiveCubeRoot * (r : ℂ)).im := by
    rw [im_one_add_mul]
    exact mul_nonneg (by positivity) h0
  refine ⟨Complex.arg_nonneg_iff.mpr him,
    (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)).2, ?_⟩
  rw [Complex.sin_arg]
  exact div_nonneg him (norm_nonneg _)

theorem sin_pi_div_thirteen_le : Real.sin (Real.pi / 13) ≤ 0.2395 := by
  have hxpos : 0 < Real.pi / 13 := by positivity
  have hx0 : (0.24165 : ℝ) ≤ Real.pi / 13 := by linarith [Real.pi_gt_d4]
  have hx1 : Real.pi / 13 ≤ (0.241662 : ℝ) := by linarith [Real.pi_lt_d4]
  have hb := Real.sin_bound (x := Real.pi / 13) (by rw [abs_of_pos hxpos]; linarith)
  rw [abs_of_pos hxpos] at hb
  have hb2 := (abs_le.mp hb).2
  have h3 : (0.0141 : ℝ) ≤ (Real.pi / 13) ^ 3 :=
    (by norm_num : (0.0141 : ℝ) ≤ 0.24165 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx0 3)
  have h5 : (Real.pi / 13) ^ 5 ≤ (0.001 : ℝ) :=
    (pow_le_pow_left₀ hxpos.le hx1 5).trans (by norm_num)
  linarith

theorem sin_pi_div_twelve_ge : (0.2572 : ℝ) ≤ Real.sin (Real.pi / 12) := by
  have hxpos : 0 < Real.pi / 12 := by positivity
  have hx0 : (0.26179 : ℝ) ≤ Real.pi / 12 := by linarith [Real.pi_gt_d4]
  have hx1 : Real.pi / 12 ≤ (0.2618 : ℝ) := by linarith [Real.pi_lt_d4]
  have hs := Real.sin_gt_sub_cube hxpos
  have h3 : (Real.pi / 12) ^ 3 ≤ (0.018 : ℝ) :=
    (pow_le_pow_left₀ hxpos.le hx1 3).trans (by norm_num)
  linarith

theorem minimalArgument_one_bounds :
    Real.pi / 13 < minimalArgument 1 ∧ minimalArgument 1 ≤ Real.pi / 12 := by
  have hr : (0 : ℝ) ≤ (1 / 2) ^ 2 := by norm_num
  have hr1 : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  have hα : minimalArgument 1 =
      Complex.arg (1 + primitiveCubeRoot * (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ)) := by
    rw [arg_one_add_mul_eq_arctan (by linarith), minimalArgument, swapRatio_one]
  obtain ⟨h0, h1, h2⟩ := arg_one_add_mul_mem hr hr1
  have hsq := sin_arg_one_add_mul_sq ((1 / 2 : ℝ) ^ 2)
  rw [← hα] at h0 h1 h2 hsq
  have hsq' : Real.sin (minimalArgument 1) ^ 2 = 3 / 52 := by rw [hsq]; norm_num
  have hpi := Real.pi_pos
  constructor
  · by_contra h
    have h' := not_lt.mp h
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h'
    have hle := hs.trans sin_pi_div_thirteen_le
    nlinarith [mul_le_mul hle hle h2 (by norm_num)]
  · by_contra h
    have h' := not_le.mp h
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 h'.le
    have hge := sin_pi_div_twelve_ge.trans hs
    nlinarith [mul_le_mul hge hge (by norm_num) h2]

theorem cor_minimal_count_one : 2 * (⌊Real.pi / minimalArgument 1⌋₊ + 1) = 26 := by
  obtain ⟨h1, h2⟩ := minimalArgument_one_bounds
  have hθ := minimalArgument_pos one_pos
  have hfl : ⌊Real.pi / minimalArgument 1⌋₊ = 12 := by
    rw [Nat.floor_eq_iff (div_nonneg Real.pi_pos.le hθ.le), le_div_iff₀ hθ, div_lt_iff₀ hθ]
    push_cast
    constructor <;> linarith
  rw [hfl]

theorem pi_lt_thirteen_mul_arg {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.pi < ((13 : ℕ) : ℝ) * Complex.arg (cubeRootOverlap a b) := by
  have h1 := (cor_minimal_argument one_pos ha hb).1
  have h2 := minimalArgument_one_bounds.1
  push_cast
  linarith

theorem cor_integer_replica_phases_minimal (g : ℕ × ℕ → ℂ) (hg : ∀ x, ‖g x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration 26 Λ → ℂ,
      SamePhase 26 (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ α β : ℕ, 1 ≤ α → 1 ≤ β →
        Filter.Tendsto (fun L : ℕ =>
          phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β)) Filter.atTop (nhds (g (α, β)))) ∧
      (∀ L : ℕ, 1 ≤ L → ∀ α β : ℕ, 1 ≤ α → 1 ≤ β →
        (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β).im = 0 ∧
        0 < (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β).re ∧
        (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) α β).im = 0 ∧
        0 < (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) α β).re) := by
  obtain ⟨f, hfc, hf1, hfg⟩ := exists_continuous_circle_extension g hg
  obtain ⟨Ref, Ψ, hsame, hRef, hconv, hedge⟩ := exists_phase_families 1 one_pos 13 (by norm_num)
    (fun a b ha hb => pi_lt_thirteen_mul_arg ha hb) f hfc.continuousOn (fun x _ => hf1 x)
  refine ⟨Ref, Ψ, hsame, fun α β hα1 hβ1 => ?_, fun L hL α β hα hβ => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hsub : ({((α : ℝ), (β : ℝ))} : Set (ℝ × ℝ)) ⊆ Set.Ici 1 ×ˢ Set.Ici 1 := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨Nat.one_le_cast.mpr hα1, Nat.one_le_cast.mpr hβ1⟩
    obtain ⟨L₀, hL₀⟩ := hconv {((α : ℝ), (β : ℝ))} isCompact_singleton hsub (ε / 2)
      (half_pos hε)
    refine ⟨L₀, fun L hL => ?_⟩
    have h : ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) α β) - f ((α : ℝ), (β : ℝ))‖ ≤ ε / 2 :=
      (hL₀ L hL _ (Set.mem_singleton _)).2
    rw [dist_eq_norm, ← hfg α β]
    linarith
  · have hα' : (0 : ℝ) < α := by exact_mod_cast hα
    have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
    have h1 := hRef L hL α β hα' hβ'
    have h2 := hedge L hL α β hα' hβ'
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end P0040
