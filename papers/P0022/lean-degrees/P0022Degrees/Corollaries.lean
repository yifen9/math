module

public import P0022Degrees.Theorems
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Field

public section

namespace P0022Degrees

open Filter Topology B0072

theorem degree_nonneg (G : GammaFactor) : 0 ≤ G.degree := by
  unfold GammaFactor.degree
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (G.lambda_pos j).le)

theorem max_degree_pos (G G' : GammaFactor) (hne : G.degree ≠ G'.degree) :
    0 < max G.degree G'.degree := by
  have h1 := degree_nonneg G
  have h2 := degree_nonneg G'
  rcases lt_or_gt_of_ne hne with h3 | h3
  · exact lt_of_le_of_lt h1 (h3.trans_le (le_max_right _ _))
  · exact lt_of_le_of_lt h2 (h3.trans_le (le_max_left _ _))

theorem cor_E_tendsto (a b : ArithmeticFunction ℂ) (G G' : GammaFactor) (m m' : ℕ)
    (g h : ℂ → ℂ) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hne : G.degree ≠ G'.degree)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      B0123.primeDiscrepancy a b x ≤ C * x ^ ε) :
    Tendsto (B0123.primeDiscrepancy a b) atTop atTop := by
  obtain ⟨C, hC⟩ := thm_E a b G G' m m' g h hsa hsb hfa hfb hne hH
  have hD : 0 < 128 * max G.degree G'.degree := by
    have := max_degree_pos G G' hne
    positivity
  have hlow : Tendsto (fun x => Real.log x / (128 * max G.degree G'.degree) - C) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-C) (Real.tendsto_log_atTop.atTop_div_const hD)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact hC x hx

theorem two_pow_rpow (k : ℕ) (α : ℝ) : ((2 : ℝ) ^ k) ^ α = ((2 : ℝ) ^ α) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

theorem sum_le_of_count {d e : ℕ → ℝ} {C K α β : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hαβ : α < β) (hd : ∀ n, 0 ≤ d n) (he : ∀ n, 0 ≤ e n) (hd0 : d 0 = 0) (hd1 : d 1 = 0)
    (hde : ∀ n : ℕ, 1 ≤ n → d n ≤ e n * (K * (n : ℝ) ^ (-β)))
    (hcount : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Iic N, e n ≤ C * (N : ℝ) ^ α) :
    ∃ B : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.Iic N, d n ≤ B := by
  set r := (2 : ℝ) ^ α * (2 : ℝ) ^ (-β) with hr
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hr1 : r < 1 := by
    rw [hr, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set A := C * K * (2 : ℝ) ^ α with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg hC hK) (by positivity)
  have hdyad : ∀ k : ℕ, ∑ n ∈ Finset.range (2 ^ k + 1), d n ≤
      A * ∑ j ∈ Finset.range k, r ^ j := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ, hd0, hd1]
    | succ k ih =>
      have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) + 1 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ k)
        omega
      rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_range_succ (fun j => r ^ j) k,
        mul_add]
      refine add_le_add ih ?_
      have hX : 0 ≤ K * ((2 : ℝ) ^ k) ^ (-β) := mul_nonneg hK (by positivity)
      have hblock : ∀ n ∈ Finset.Ico (2 ^ k + 1) (2 ^ (k + 1) + 1),
          d n ≤ e n * (K * ((2 : ℝ) ^ k) ^ (-β)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hkn : (2 ^ k : ℕ) ≤ n := by omega
        refine (hde n (by omega)).trans ?_
        apply mul_le_mul_of_nonneg_left _ (he n)
        apply mul_le_mul_of_nonneg_left _ hK
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        exact_mod_cast hkn
      calc ∑ n ∈ Finset.Ico (2 ^ k + 1) (2 ^ (k + 1) + 1), d n
          ≤ ∑ n ∈ Finset.Ico (2 ^ k + 1) (2 ^ (k + 1) + 1),
              e n * (K * ((2 : ℝ) ^ k) ^ (-β)) := Finset.sum_le_sum hblock
        _ = (∑ n ∈ Finset.Ico (2 ^ k + 1) (2 ^ (k + 1) + 1), e n) *
              (K * ((2 : ℝ) ^ k) ^ (-β)) := by rw [Finset.sum_mul]
        _ ≤ (∑ n ∈ Finset.Iic (2 ^ (k + 1)), e n) * (K * ((2 : ℝ) ^ k) ^ (-β)) := by
            apply mul_le_mul_of_nonneg_right _ hX
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => he n
            intro n hn
            rw [Finset.mem_Ico] at hn
            rw [Finset.mem_Iic]
            omega
        _ ≤ (C * (((2 ^ (k + 1) : ℕ) : ℝ)) ^ α) * (K * ((2 : ℝ) ^ k) ^ (-β)) :=
            mul_le_mul_of_nonneg_right (hcount _ Nat.one_le_two_pow) hX
        _ = A * r ^ k := by
            push_cast
            rw [two_pow_rpow, two_pow_rpow, hA, hr, mul_pow, pow_succ]
            ring
  have hgeo : ∀ k : ℕ, ∑ j ∈ Finset.range k, r ^ j ≤ (1 - r)⁻¹ := fun k => by
    rw [← tsum_geometric_of_lt_one hr0.le hr1]
    exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun j _ => by positivity
  refine ⟨A * (1 - r)⁻¹, fun N => ?_⟩
  have hN : N < 2 ^ N + 1 := by
    have := Nat.lt_two_pow_self (n := N)
    omega
  calc ∑ n ∈ Finset.Iic N, d n ≤ ∑ n ∈ Finset.range (2 ^ N + 1), d n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hd n
        intro n hn
        rw [Finset.mem_Iic] at hn
        rw [Finset.mem_range]
        omega
    _ ≤ A * ∑ j ∈ Finset.range N, r ^ j := hdyad N
    _ ≤ A * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (hgeo N) hA0

open Classical in
theorem primeDiscrepancy_bounded_of_thin (a b : ArithmeticFunction ℂ) (hra : RamanujanBound a)
    (hrb : RamanujanBound b)
    (hthin : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      (((Finset.Iic ⌊x⌋₊).filter fun p => p.Prime ∧ a p ≠ b p).card : ℝ) ≤
        C * x ^ (1 / 2 - δ)) :
    ∃ B : ℝ, ∀ x : ℝ, B0123.primeDiscrepancy a b x ≤ B := by
  obtain ⟨δ, hδ, C, hC⟩ := hthin
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 le_rfl
    rw [Real.one_rpow, mul_one] at h1
    exact (Nat.cast_nonneg _).trans h1
  set δ' := min δ (1 / 4) with hδ'
  have hδ'0 : 0 < δ' := by
    rw [hδ']
    exact lt_min hδ (by norm_num)
  have hδ'δ : δ' ≤ δ := by
    rw [hδ']
    exact min_le_left _ _
  have hδ'4 : δ' ≤ 1 / 4 := by
    rw [hδ']
    exact min_le_right _ _
  set ε := δ' / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]
    exact half_pos hδ'0
  obtain ⟨Ka, hKa⟩ := hra ε hε0
  obtain ⟨Kb, hKb⟩ := hrb ε hε0
  have hKa0 : 0 ≤ Ka := by
    have h1 := hKa 1
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hKb0 : 0 ≤ Kb := by
    have h1 := hKb 1
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact (norm_nonneg _).trans h1
  obtain ⟨B, hB⟩ := sum_le_of_count
    (d := fun n => if n.Prime then ‖a n - b n‖ / Real.sqrt n else 0)
    (e := fun n => if n.Prime ∧ a n ≠ b n then 1 else 0)
    (C := C) (K := Ka + Kb) (α := 1 / 2 - δ') (β := 1 / 2 - ε) hC0 (add_nonneg hKa0 hKb0)
    (by linarith) (by linarith)
    (fun n => by
      split_ifs <;> positivity)
    (fun n => by
      split_ifs <;> norm_num)
    (by simp [Nat.not_prime_zero]) (by simp [Nat.not_prime_one])
    (fun n hn => by
      by_cases hp : n.Prime
      · by_cases hab : a n = b n
        · simp [hp, hab]
        · have e1 : (if n.Prime then ‖a n - b n‖ / Real.sqrt n else 0) =
              ‖a n - b n‖ / Real.sqrt n := by simp [hp]
          have e2 : (if n.Prime ∧ a n ≠ b n then (1 : ℝ) else 0) = 1 := by simp [hp, hab]
          rw [e1, e2, one_mul]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
          calc ‖a n - b n‖ / Real.sqrt n ≤ ((Ka + Kb) * (n : ℝ) ^ ε) / Real.sqrt n := by
                apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
                calc ‖a n - b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_sub_le _ _
                  _ ≤ Ka * (n : ℝ) ^ ε + Kb * (n : ℝ) ^ ε := add_le_add (hKa n) (hKb n)
                  _ = (Ka + Kb) * (n : ℝ) ^ ε := by ring
            _ = (Ka + Kb) * (n : ℝ) ^ (-(1 / 2 - ε)) := by
                rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hn0]
                congr 2
                ring
      · simp [hp])
    (fun N hN => by
      have h1 := hC N (by exact_mod_cast hN)
      rw [Nat.floor_natCast] at h1
      have h2 : (N : ℝ) ^ (1 / 2 - δ) ≤ (N : ℝ) ^ (1 / 2 - δ') :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
      rw [← Finset.natCast_card_filter]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0))
  refine ⟨B, fun x => ?_⟩
  rw [B0123.primeDiscrepancy_eq_sum]
  exact hB ⌊x⌋₊

open Classical in
theorem cor_E_thin (a b : ArithmeticFunction ℂ) (G G' : GammaFactor) (m m' : ℕ)
    (g h : ℂ → ℂ) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hthin : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      (((Finset.Iic ⌊x⌋₊).filter fun p => p.Prime ∧ a p ≠ b p).card : ℝ) ≤
        C * x ^ (1 / 2 - δ)) :
    G.degree = G'.degree := by
  obtain ⟨B, hB⟩ := primeDiscrepancy_bounded_of_thin a b hsa.2.1 hsb.2.1 hthin
  refine cor_E_criterion a b G G' m m' g h hsa hsb hfa hfb ?_
  have hlim : Tendsto (fun x => B / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (B0123.primeDiscrepancy_nonneg a b x) (Real.log_nonneg hx)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_le_div_of_nonneg_right (hB x) (Real.log_nonneg hx)

theorem exists_boundaryValue_local_all {ℓ A B : ℂ → ℂ}
    (hℓ : DifferentiableOn ℂ ℓ {s | 1 / 2 < s.re})
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → A s = Complex.exp (ℓ s) * B s)
    (hB1 : ∀ s : ℂ, 1 < s.re → B s ≠ 0) (t₁ : ℝ) :
    ∃ δ > 0, ∃ lg : ℂ → ℂ,
      DifferentiableOn ℂ lg (Metric.ball (B0123.criticalPoint t₁) δ) ∧
      (∀ s ∈ Metric.ball (B0123.criticalPoint t₁) δ, 1 / 2 < s.re →
        ℓ s = (B0123.orderDifference A B (B0123.criticalPoint t₁) : ℂ) *
          Complex.log (s - B0123.criticalPoint t₁) + lg s) ∧
      (∀ t : ℝ, t ≠ t₁ → |t - t₁| < δ →
        A (B0123.criticalPoint t) ≠ 0 ∧ B (B0123.criticalPoint t) ≠ 0) ∧
      ∀ t : ℝ, |t - t₁| < δ →
        B0123.boundaryValue ℓ t = B0123.orderDifference A B (B0123.criticalPoint t₁) *
          Complex.arg (B0123.criticalPoint t - B0123.criticalPoint t₁) +
            (lg (B0123.criticalPoint t)).im := by
  obtain ⟨δ, hδ, lg, hlg, heq, hne, hval⟩ :=
    B0123.exists_boundaryValue_local hℓ hA hB hid hB1 t₁
  refine ⟨δ, hδ, lg, hlg, heq, hne, fun t ht => ?_⟩
  by_cases htt : t = t₁
  · rw [htt, sub_self, Complex.arg_zero, mul_zero, zero_add]
    apply B0123.boundaryValue_eq_of_tendsto
    have hρb : B0123.criticalPoint t₁ ∈ Metric.ball (B0123.criticalPoint t₁) δ :=
      Metric.mem_ball_self hδ
    have hpath : Continuous fun x : ℝ => (((1 / 2 + x : ℝ) : ℂ) + t₁ * Complex.I) := by
      fun_prop
    have hpath0 : (((1 / 2 + 0 : ℝ) : ℂ) + t₁ * Complex.I) = B0123.criticalPoint t₁ := by
      simp [B0123.criticalPoint]
    have hp0 : Tendsto (fun x : ℝ => (((1 / 2 + x : ℝ) : ℂ) + t₁ * Complex.I)) (𝓝 0)
        (𝓝 (B0123.criticalPoint t₁)) := by
      have := hpath.tendsto 0
      rwa [hpath0] at this
    have hlgc : Tendsto (fun x : ℝ => (lg (((1 / 2 + x : ℝ) : ℂ) + t₁ * Complex.I)).im)
        (𝓝[>] 0) (𝓝 (lg (B0123.criticalPoint t₁)).im) :=
      ((Complex.continuous_im.tendsto _).comp ((hlg.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hρb)).tendsto.comp hp0)).mono_left nhdsWithin_le_nhds
    refine hlgc.congr' ?_
    have hball : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        (((1 / 2 + x : ℝ) : ℂ) + t₁ * Complex.I) ∈ Metric.ball (B0123.criticalPoint t₁) δ :=
      nhdsWithin_le_nhds (hp0.eventually (Metric.isOpen_ball.mem_nhds hρb))
    filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
    have hre : 1 / 2 < ((((1 / 2 + x : ℝ) : ℂ) + t₁ * Complex.I)).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith [hx0.out]
    have hsub : (((1 / 2 + x : ℝ) : ℂ) + t₁ * Complex.I) - B0123.criticalPoint t₁ =
        (x : ℂ) := by
      rw [B0123.criticalPoint]
      push_cast
      ring
    rw [heq _ hx hre, hsub, Complex.add_im, Complex.mul_im, Complex.log_im,
      Complex.arg_ofReal_of_nonneg hx0.out.le]
    simp
  · exact hval t ht (Or.inl htt)

section Moment

open MeasureTheory Set
open scoped Real

theorem laplace_exp_cos (k s : ℝ) (hs : 0 < s) :
    Integrable (fun x : ℝ => Real.exp (-(x * s)) * Real.cos (k * x))
      (volume.restrict (Ioi 0)) ∧
    ∫ x in Ioi 0, Real.exp (-(x * s)) * Real.cos (k * x) = s / (s ^ 2 + k ^ 2) := by
  have ha : (-(s : ℂ) + k * Complex.I).re < 0 := by simp [hs]
  have ha0 : (-(s : ℂ) + k * Complex.I) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at ha
    exact lt_irrefl _ ha
  have hint := integrableOn_exp_mul_complex_Ioi ha 0
  have hpt : ∀ x : ℝ, (Complex.exp ((-(s : ℂ) + k * Complex.I) * x)).re =
      Real.exp (-(x * s)) * Real.cos (k * x) := by
    intro x
    have hz : (-(s : ℂ) + k * Complex.I) * (x : ℂ) =
        ((-(x * s) : ℝ) : ℂ) + ((k * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hre := Integrable.re hint
  simp only [RCLike.re_to_complex, hpt] at hre
  refine ⟨hre, ?_⟩
  have hD : (s : ℂ) ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (s ^ 2 + k ^ 2 : ℝ) ≠ 0)
  have hDinv : ((s : ℂ) ^ 2 + (k : ℂ) ^ 2) * ((s : ℂ) ^ 2 + (k : ℂ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ hD
  have hval : -Complex.exp ((-(s : ℂ) + k * Complex.I) * ((0 : ℝ) : ℂ)) /
      (-(s : ℂ) + k * Complex.I) =
      ((s / (s ^ 2 + k ^ 2) : ℝ) : ℂ) + ((k / (s ^ 2 + k ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_iff ha0]
    push_cast
    linear_combination hDinv -
      ((k : ℂ) ^ 2 * ((s : ℂ) ^ 2 + (k : ℂ) ^ 2)⁻¹) * Complex.I_sq
  have h1 := integral_re hint
  simp only [RCLike.re_to_complex, hpt] at h1
  rw [h1, integral_exp_mul_complex_Ioi ha 0, hval]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

theorem laplace_exp_sin_pow_four (s : ℝ) (hs : 0 < s) :
    ∫ x in Ioi 0, Real.exp (-(x * s)) * Real.sin x ^ 4 =
      24 / (s * (s ^ 2 + 4) * (s ^ 2 + 16)) := by
  obtain ⟨i0, e0⟩ := laplace_exp_cos 0 s hs
  obtain ⟨i2, e2⟩ := laplace_exp_cos 2 s hs
  obtain ⟨i4, e4⟩ := laplace_exp_cos 4 s hs
  have hpt : ∀ x : ℝ, Real.exp (-(x * s)) * Real.sin x ^ 4 =
      (3 * (Real.exp (-(x * s)) * Real.cos (0 * x)) -
        4 * (Real.exp (-(x * s)) * Real.cos (2 * x)) +
        Real.exp (-(x * s)) * Real.cos (4 * x)) / 8 := by
    intro x
    rw [zero_mul, Real.cos_zero, show (4 : ℝ) * x = 2 * (2 * x) by ring,
      Real.cos_two_mul (2 * x), Real.cos_two_mul x]
    linear_combination (Real.exp (-(x * s)) * (Real.sin x ^ 2 + 1 - Real.cos x ^ 2)) *
      Real.sin_sq_add_cos_sq x
  have hA : Integrable (fun x : ℝ => 3 * (Real.exp (-(x * s)) * Real.cos (0 * x)) -
      4 * (Real.exp (-(x * s)) * Real.cos (2 * x))) (volume.restrict (Ioi 0)) :=
    (i0.const_mul 3).sub (i2.const_mul 4)
  calc ∫ x in Ioi 0, Real.exp (-(x * s)) * Real.sin x ^ 4
      = ∫ x in Ioi 0, (3 * (Real.exp (-(x * s)) * Real.cos (0 * x)) -
          4 * (Real.exp (-(x * s)) * Real.cos (2 * x)) +
          Real.exp (-(x * s)) * Real.cos (4 * x)) / 8 :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => hpt x
    _ = 24 / (s * (s ^ 2 + 4) * (s ^ 2 + 16)) := by
        rw [integral_div, integral_add hA i4, integral_sub (i0.const_mul 3) (i2.const_mul 4),
          integral_const_mul, integral_const_mul, e0, e2, e4]
        field

theorem integral_sq_mul_exp_neg (x : ℝ) (hx : 0 < x) :
    ∫ s in Ioi 0, s ^ 2 * Real.exp (-(x * s)) = 2 / x ^ 3 := by
  have hG : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0),
      Real.Gamma_one]
    norm_num
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := x) (by norm_num) hx
  rw [hG] at h
  calc ∫ s in Ioi 0, s ^ 2 * Real.exp (-(x * s))
      = ∫ s in Ioi 0, s ^ ((3 : ℝ) - 1) * Real.exp (-(x * s)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ = 2 / x ^ 3 := by
        rw [h, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div, inv_pow]
        ring

theorem integrable_sq_mul_exp_neg (x : ℝ) (hx : 0 < x) :
    Integrable (fun s : ℝ => s ^ 2 * Real.exp (-(x * s))) (volume.restrict (Ioi 0)) := by
  by_contra hn
  have h := integral_undef hn
  rw [integral_sq_mul_exp_neg x hx] at h
  have : (0 : ℝ) < 2 / x ^ 3 := by positivity
  linarith

theorem jacksonKernel_abs (y : ℝ) : B0123.jacksonKernel |y| = B0123.jacksonKernel y := by
  rcases abs_choice y with h | h
  · rw [h]
  · rw [h]
    simp only [B0123.jacksonKernel, neg_div, Real.sinc_neg]

theorem four_mul_jacksonKernel (u : ℝ) (hu : 0 < u) :
    4 * u * B0123.jacksonKernel (4 * u) = 3 / (2 * π) * (Real.sin u ^ 4 / u ^ 3) := by
  rw [B0123.jacksonKernel, show 4 * u / 4 = u by ring, Real.sinc_of_ne_zero hu.ne']
  field

theorem integrable_sin_pow_four_div_cube :
    Integrable (fun x : ℝ => Real.sin x ^ 4 / x ^ 3) (volume.restrict (Ioi 0)) := by
  have h1 : Integrable (fun u : ℝ => |4 * u| * B0123.jacksonKernel (4 * u)) :=
    B0123.integrable_abs_mul_jacksonKernel.comp_mul_left' (by norm_num)
  refine ((h1.restrict (s := Ioi 0)).const_mul (2 * π / 3)).congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu' : (0 : ℝ) < u := hu
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * u), four_mul_jacksonKernel u hu']
  field

theorem integral_twelve_mul_div :
    ∫ s in Ioi 0, 12 * s / ((s ^ 2 + 4) * (s ^ 2 + 16)) = Real.log 2 := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
      (fun s : ℝ => (Real.log (s ^ 2 + 4) - Real.log (s ^ 2 + 16)) / 2)
      (12 * x / ((x ^ 2 + 4) * (x ^ 2 + 16))) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + 4) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const 4
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 + 16) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const 16
    have h := ((h1.log (by positivity : x ^ 2 + 4 ≠ 0)).sub
      (h2.log (by positivity : x ^ 2 + 16 ≠ 0))).div_const 2
    convert h using 1
    field
  have hc : Continuous fun s : ℝ => (Real.log (s ^ 2 + 4) - Real.log (s ^ 2 + 16)) / 2 := by
    have c1 : Continuous fun s : ℝ => s ^ 2 + 4 := by fun_prop
    have c2 : Continuous fun s : ℝ => s ^ 2 + 16 := by fun_prop
    exact ((c1.log fun s => (by positivity : s ^ 2 + 4 ≠ 0)).sub
      (c2.log fun s => (by positivity : s ^ 2 + 16 ≠ 0))).div_const 2
  have hq : Tendsto (fun s : ℝ => 1 - 12 / (s ^ 2 + 16)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ => 12 / (s ^ 2 + 16)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 16 (tendsto_pow_atTop two_ne_zero))
    have := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub h0
    rwa [sub_zero] at this
  have hl : Tendsto (fun s : ℝ => Real.log (1 - 12 / (s ^ 2 + 16)) / 2) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).div_const 2
    rw [Real.log_one, zero_div] at this
    exact this
  have hlim : Tendsto (fun s : ℝ => (Real.log (s ^ 2 + 4) - Real.log (s ^ 2 + 16)) / 2)
      atTop (𝓝 0) := by
    refine hl.congr fun s => ?_
    rw [← Real.log_div (by positivity : s ^ 2 + 4 ≠ 0) (by positivity : s ^ 2 + 16 ≠ 0)]
    congr 2
    field
  have hint := integrableOn_Ioi_deriv_of_nonneg hc.continuousWithinAt hd
    (fun x hx => by
      have : (0 : ℝ) < x := hx
      positivity) hlim
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hint hlim
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have e16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  refine h.trans ?_
  show (0 : ℝ) - (Real.log (0 ^ 2 + 4) - Real.log (0 ^ 2 + 16)) / 2 = Real.log 2
  rw [show (0 : ℝ) ^ 2 + 4 = 4 by norm_num, show (0 : ℝ) ^ 2 + 16 = 16 by norm_num, e4, e16]
  ring

theorem integral_sin_pow_four_div_cube :
    ∫ x in Ioi 0, Real.sin x ^ 4 / x ^ 3 = Real.log 2 := by
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun x s : ℝ => s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      p.2 ^ 2 * Real.exp (-(p.1 * p.2)) * (Real.sin p.1 ^ 4 / 2)).aestronglyMeasurable
  have hint : Integrable
      (Function.uncurry fun x s : ℝ => s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      exact (integrable_sq_mul_exp_neg x hx).mul_const (Real.sin x ^ 4 / 2)
    · refine integrable_sin_pow_four_div_cube.congr ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hx' : (0 : ℝ) < x := hx
      have hn : (fun s : ℝ => ‖s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2)‖) =
          fun s => s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2) :=
        funext fun s => Real.norm_of_nonneg (by positivity)
      simp only [Function.uncurry_apply_pair]
      rw [hn, integral_mul_const, integral_sq_mul_exp_neg x hx']
      ring
  have hA : ∫ x in Ioi 0, ∫ s in Ioi 0, s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2) =
      ∫ x in Ioi 0, Real.sin x ^ 4 / x ^ 3 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [integral_mul_const, integral_sq_mul_exp_neg x hx]
    ring
  have hB : ∫ s in Ioi 0, ∫ x in Ioi 0, s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2) =
      ∫ s in Ioi 0, 12 * s / ((s ^ 2 + 4) * (s ^ 2 + 16)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) < s := hs
    have e : (fun x : ℝ => s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2)) =
        fun x => s ^ 2 / 2 * (Real.exp (-(x * s)) * Real.sin x ^ 4) :=
      funext fun x => by ring
    rw [e, integral_const_mul, laplace_exp_sin_pow_four s hs']
    field
  calc ∫ x in Ioi 0, Real.sin x ^ 4 / x ^ 3
      = ∫ x in Ioi 0, ∫ s in Ioi 0, s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2) :=
        hA.symm
    _ = ∫ s in Ioi 0, ∫ x in Ioi 0, s ^ 2 * Real.exp (-(x * s)) * (Real.sin x ^ 4 / 2) :=
        integral_integral_swap hint
    _ = ∫ s in Ioi 0, 12 * s / ((s ^ 2 + 4) * (s ^ 2 + 16)) := hB
    _ = Real.log 2 := integral_twelve_mul_div

theorem integral_abs_mul_jacksonKernel_eq :
    ∫ y, |y| * B0123.jacksonKernel y = 12 * Real.log 2 / π := by
  have hsc : ∫ y in Ioi 0, y * B0123.jacksonKernel y =
      4 * ∫ u in Ioi 0, 4 * u * B0123.jacksonKernel (4 * u) := by
    have h := integral_comp_mul_left_Ioi (fun y => y * B0123.jacksonKernel y) 0
      (by norm_num : (0 : ℝ) < 4)
    simp only [mul_zero, smul_eq_mul] at h
    rw [h]
    ring
  have h3 : ∫ u in Ioi 0, 4 * u * B0123.jacksonKernel (4 * u) =
      3 / (2 * π) * ∫ u in Ioi 0, Real.sin u ^ 4 / u ^ 3 := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => four_mul_jacksonKernel u hu
  calc ∫ y, |y| * B0123.jacksonKernel y = ∫ y, |y| * B0123.jacksonKernel |y| := by
        simp only [jacksonKernel_abs]
    _ = 2 * ∫ y in Ioi 0, y * B0123.jacksonKernel y :=
        integral_comp_abs (f := fun y => y * B0123.jacksonKernel y)
    _ = 2 * (4 * (3 / (2 * π) * ∫ u in Ioi 0, Real.sin u ^ 4 / u ^ 3)) := by
        rw [hsc, h3]
    _ = 12 * Real.log 2 / π := by
        rw [integral_sin_pow_four_div_cube]
        field

end Moment

end P0022Degrees
