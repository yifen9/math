module

public import P0022.FunctionA
public import P0022.LeftZeros

public section

namespace P0022

open B0072 Complex Filter Finset Topology
open scoped ComplexConjugate ArithmeticFunction.zeta

theorem prod_primitive_eq_one {r : ℕ} {P : Fin r → ArithmeticFunction ℂ}
    (hP : ∀ i, IsPrimitive (P i)) (hprod : ∏ i, P i = 1) : r = 0 := by
  have hPS : ∀ i, SelbergClass (P i) := fun i => (hP i).1
  have hsum : ∑ i, Selberg.degree (P i) = 0 := by
    rw [← degree_finset_prod univ hPS, hprod, degree_one]
  have h1 : ∑ _i : Fin r, (1 : ℝ) ≤ ∑ i, Selberg.degree (P i) :=
    sum_le_sum fun i _ => Selberg.degree_gap (P i) (hPS i).member (hP i).2.1
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum] at h1
  have h2 : r ≤ 0 := by exact_mod_cast h1
  omega

theorem aux_coeff_not_mem (X : AuxiliaryLFunction) :
    ¬ SelbergClass (Selberg.cmult fun p => (X.t p : ℂ)) := by
  intro h
  have hb : SelbergClass ((ζ : ArithmeticFunction ℂ) ^ 127 * X.coeff) :=
    (selbergClass_iff _).mpr ((selbergClass_zeta_pow 127).mul ((selbergClass_iff _).mp h))
  refine cor_zeta_not_dvd X.hasFunctionalEquation (fun s hs => X.continuation_eq_zero_iff hs)
    hb ?_
  rw [AuxiliaryLFunction.function]
  ring

theorem exists_aux_simple_zeros : ∃ X : AuxiliaryLFunction,
    (∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) ∧ {s | X.Λ s = 0}.Infinite := by
  set P := kernelParams
  obtain ⟨C, hC, hlow⟩ := re_logDeriv_gammaRatio_ge
  obtain ⟨CH, hCH, ⟨K⟩⟩ := Selberg.Reflection.kernel_zeta (X := Selberg.chars0)
    (fun _ _ => rfl) (fun _ => rfl) (σ₀ := 3 / 4 - P.θ)
    (by show (1 : ℝ) / 2 < 3 / 4 - 1 / 8; norm_num)
  obtain ⟨hη0, H⟩ := Selberg.Reflection.prop_rh P CH 0 hCH le_rfl P.ts_pos.le (by norm_num)
  have hev := Selberg.Artin.gammaGen P (by show (1 : ℝ) / 8 < 1 / 2; norm_num) (D := 32)
    (A := 0) (by show (1 : ℝ) < (32 - 2 * (1 / 8)) * (1 / 8); norm_num)
    (by show (0 : ℝ) < (32 - 2 * (1 / 8)) * (1 / 8); norm_num) hC Selberg.chars0
    (fun _ => rfl) (fun _ _ => (hasSum_fintype _).summable) hη0 (Selberg.Reflection.lstar P 0)
  obtain ⟨L, hL, hL1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨Γ, hG, hω, hℓ, -, hl, hη, -⟩ := hL (fun _ => 1) (fun _ => norm_one)
    (fun _ => (map_one _).symm) (fun _ => gammaRatio L)
    (fun _ _ hs => ⟨differentiableAt_gammaRatio hL0 hs, gammaRatio_ne_zero hL0 hs⟩)
    (fun _ => rfl) (fun _ s => conj_gammaRatio hL0 s) (fun i s hs _ => by
      have hq : Selberg.chars0.q i = 1 := rfl
      rw [hq, Real.log_one, mul_zero, zero_add]
      have := hlow L hL1 s hs
      norm_num at this ⊢
      linarith)
  obtain ⟨tp, htp, Λ, hΛ⟩ := H Selberg.chars0 Γ (Selberg.powLocal P) K (fun _ => 0)
    (fun p => by simp) (fun _ t => hl () t) hη
  obtain ⟨hser, hent, hfe, hconj, hzero, hinf, hb1, hb2⟩ := hΛ ()
  set t : ℕ → ℝ := fun m => if h : m.Prime then tp ⟨m, h⟩ else 0 with ht
  have htp' : ∀ p : Nat.Primes, t p = tp p := fun p => by
    simp only [ht, dite_eq_left p.prop]
    rfl
  have hG' : Γ.G () = gammaRatio L := funext fun s => hG () s
  have hfe' : ∀ s, Λ () (1 - s) = Λ () s := fun s => by
    have := hfe (1 - s)
    rw [show Γ.ω () = 1 from hω (), one_mul, sub_sub_cancel] at this
    exact this
  have hlog : ∀ y : ℝ, Real.log (Selberg.chars0.q () * (L + |y|)) ≤
      Real.log (L * (2 + |y|)) := fun y => by
    have hq : Selberg.chars0.q () = 1 := rfl
    rw [hq, one_mul]
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg y])
  have hexp : ∀ y : ℝ, Real.exp (Selberg.Reflection.Cth P.θ + P.r * Γ.ℓ () y) ≤
      Real.exp (Selberg.Reflection.Cth P.θ + P.r * Real.log (L * (2 + |y|))) := fun y => by
    refine Real.exp_le_exp.mpr (add_le_add_right ?_ _)
    rw [hℓ]
    exact mul_le_mul_of_nonneg_left (hlog y) P.r_pos.le
  obtain ⟨M, hM, hGb⟩ := norm_gammaRatio_le hL0
  refine ⟨⟨L, hL1, t, Λ (), ?_, hent, ?_, ?_, hfe', ?_⟩, hzero, hinf⟩
  · intro p hp
    have := htp ⟨p, hp⟩
    simp only [ht, dite_eq_left hp]
    have hts : P.ts = 1 := rfl
    linarith [this.1.trans this.2]
  · refine Selberg.order_of_rh (Λ := Λ ()) (G := Γ.G ()) (θ := P.θ) (r := P.r)
      (C := Selberg.Reflection.Cth P.θ) (Q := L) (M := M) P.θ_lt P.r_pos.le hL0 hM
      (fun w hw => by rw [hG']; exact hGb w hw) hfe' (fun z hz => ?_) (fun z hz => ?_)
    · exact (hb1 z hz).trans (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))
    · exact (hb2 z hz).trans (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))
  · intro s hs
    have hs' : 1 / 2 + P.θ < s.re := by
      have : P.θ = 1 / 8 := rfl
      linarith
    obtain ⟨hsum, Fs, hprod, hΛs⟩ := hser s hs'
    rw [hΛs, hG']
    congr 1
    set f : Nat.Primes × ℕ → ℂ := fun x =>
      (((tp x.1 + 0) ^ (x.2 + 1) : ℝ) : ℂ) * (1 * (x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) /
        ((x.2 : ℂ) + 1) with hf
    have hfs : Summable f := Summable.of_norm hsum
    have h1 : HasSum (fun p : Nat.Primes => ∑' k, f (p, k)) (∑' x, f x) :=
      hfs.hasSum.prod_fiberwise fun p => (hfs.prod_factor p).hasSum
    have h2 := h1.cexp
    have hF : Fs = Complex.exp (∑' x, f x) := hprod.unique h2
    rw [hF, Selberg.cmult_lseries_exp (fun p hp => by
      simp only [ht, dite_eq_left hp, Complex.norm_real, Real.norm_eq_abs]
      have := htp ⟨p, hp⟩
      have hts : P.ts = 1 := rfl
      linarith [this.1.trans this.2]) hs, hfs.tsum_prod]
    congr 1
    refine tsum_congr fun p => tsum_congr fun k => ?_
    rw [hf, htp']
    have e : -(((k : ℂ) + 1) * s) = ((k + 1 : ℕ) : ℂ) * -s := by push_cast; ring
    rw [e, Complex.cpow_nat_mul]
    push_cast
    ring
  · intro s
    have := hconj (conj s)
    rw [Complex.conj_conj] at this
    exact this

theorem aux_order_eq (X : AuxiliaryLFunction) {ρ : ℂ} (hre : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderAt X.continuation ρ =
      128 • analyticOrderAt riemannZeta ρ + analyticOrderAt X.Λ ρ := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  set h : ℂ → ℂ := fun s => (s - 1) ^ 128 / gammaRatio X.L s with hh
  have hha : AnalyticAt ℂ h ρ := by
    have hd : DifferentiableOn ℂ h {s | 0 < s.re} := fun s hs =>
      (((differentiableAt_id.sub_const 1).pow 128).div
        (differentiableAt_gammaRatio X.L_pos hs)
          (gammaRatio_ne_zero X.L_pos hs)).differentiableWithinAt
    exact hd.analyticAt (hU.mem_nhds hre)
  have hh0 : analyticOrderAt h ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr
    (div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h1)) (gammaRatio_ne_zero X.L_pos hre)))
  have hz : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr h1)
  have hΛ : AnalyticAt ℂ X.Λ ρ := X.entire.analyticAt ρ
  have he : X.continuation =ᶠ[𝓝 ρ] riemannZeta ^ 128 * (X.Λ * h) := by
    filter_upwards [hU.mem_nhds hre, eventually_ne_nhds h1] with s hs hs1
    rw [X.continuation_eq_mul hs hs1]
    simp only [Pi.mul_apply, Pi.pow_apply, hh]
    ring
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (hz.pow 128) (hΛ.mul hha),
    analyticOrderAt_pow hz, analyticOrderAt_mul hΛ hha, hh0, add_zero]

theorem aux_orderNat_eq (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) (ρ : ℂ) :
    analyticOrderNatAt X.Λ ρ = if X.Λ ρ = 0 then 1 else 0 := by
  have hΛ : AnalyticAt ℂ X.Λ ρ := X.entire.analyticAt ρ
  split_ifs with h0
  · rw [analyticOrderNatAt, hΛ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 (hz ρ h0).2,
      ENat.toNat_one]
  · rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr h0), ENat.toNat_zero]

theorem cor_simple_zeros : ∃ (F : ArithmeticFunction ℂ) (G : GammaFactor) (g : ℂ → ℂ),
    SelbergClass F ∧ G.r = 128 ∧ (∀ j, G.lambda j = 1 / √2 ∧ G.mu j = 0) ∧ G.omega = 1 ∧
    HasFunctionalEquation F G 128 g ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ) ∧
    (∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ))) ∧
    ∃ e : ℂ → ℕ, (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      analyticOrderNatAt g ρ = 128 * analyticOrderNatAt riemannZeta ρ + e ρ ∧ e ρ ≤ 1 ∧
        (e ρ = 1 → ρ.re = 1 / 2)) ∧
      {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ e ρ = 1}.Infinite := by
  obtain ⟨X, hz, hinf⟩ := exists_aux_simple_zeros
  refine ⟨X.function, X.gammaFactor, X.continuation, X.selbergClass_function, rfl,
    fun _ => ⟨rfl, rfl⟩, rfl, X.hasFunctionalEquation,
    fun _ _ h1 h2 => X.le_analyticOrderNatAt h1 h2, fun _ hs => X.continuation_eq_zero_iff hs,
    analyticOrderNatAt X.Λ, fun ρ h1 h2 => ?_, hinf.mono fun ρ hρ => ?_⟩
  · have h1' : ρ ≠ 1 := ne_one_of_re_ne h2.ne
    have hord := aux_order_eq X h1 h1'
    have htop := analyticOrderAt_ne_top X.selbergClass_function X.hasFunctionalEquation ρ
    rw [hord] at htop
    have ht1 : 128 • analyticOrderAt riemannZeta ρ ≠ ⊤ := fun h => htop (by rw [h, top_add])
    have ht2 : analyticOrderAt X.Λ ρ ≠ ⊤ := fun h => htop (by rw [h, add_top])
    have hΛo := aux_orderNat_eq X hz ρ
    refine ⟨?_, ?_, fun he => ?_⟩
    · simp only [analyticOrderNatAt]
      rw [hord, ENat.toNat_add ht1 ht2, nsmul_eq_mul, ENat.toNat_mul]
      simp
    · rw [hΛo]
      split_ifs <;> norm_num
    · by_cases h0 : X.Λ ρ = 0
      · exact (hz ρ h0).1
      · rw [hΛo, ite_eq_right h0] at he
        exact absurd he zero_ne_one
  · have h0 : X.Λ ρ = 0 := hρ
    have hre := (hz ρ h0).1
    refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_⟩
    rw [aux_orderNat_eq X hz ρ, ite_eq_left h0]

theorem aux_exact_orders (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) :
    (∀ n : ℕ, 0 < n → analyticOrderNatAt X.continuation ((-(n * √2) : ℝ) : ℂ) = 128) ∧
      X.continuation 1 ≠ 0 ∧ X.continuation 0 ≠ 0 := by
  have hΛ : ∀ s : ℂ, s.re ≠ 1 / 2 → X.Λ s ≠ 0 := fun s hs h0 => hs (hz s h0).1
  have hc0 : ((1 / √2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr inv_sqrt_two_pos.ne'
  have hsq : √2 ≠ 0 := by positivity
  have hxi1 : riemannXi 1 = 1 / 2 := by simp [riemannXi]
  have hxi0 : riemannXi 0 = 1 / 2 := by simp [riemannXi]
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s0, hs0⟩ : ∃ s0 : ℂ, s0 = ((-(((k + 1 : ℕ) : ℝ) * √2)) : ℝ) := ⟨_, rfl⟩
    rw [← hs0]
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * √2 := by positivity
    have hre : s0.re < 0 := by
      rw [hs0, ofReal_re]
      linarith
    have hs00 : s0 ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre
    have hs01 : s0 ≠ 1 := ne_one_of_re_ne (hre.trans one_pos).ne
    have hζ : riemannZeta s0 ≠ 0 := by
      intro h0
      have hfe := hasFunctionalEquation_of_continuation zeta_continuation
      have hm : zetaMulSubOne s0 = 0 := (zetaMulSubOne_eq_zero_iff hs01).mpr h0
      obtain ⟨j, k', hk'⟩ := (eq_zero_iff_of_re_neg selbergClass_zeta hfe hre).mp hm
      change ((1 / 2 : ℝ) : ℂ) * s0 + 0 = -(k' : ℂ) at hk'
      rw [add_zero, hs0] at hk'
      have hk'' : (1 / 2 : ℝ) * (-(((k + 1 : ℕ) : ℝ) * √2)) = -(k' : ℝ) := by
        exact_mod_cast hk'
      exact (irrational_sqrt_two.natCast_mul (Nat.succ_ne_zero k)).ne_nat (2 * k')
        (by push_cast at hk'' ⊢; linarith)
    have hcz : completedRiemannZeta s0 ≠ 0 := fun h =>
      hζ (by rw [riemannZeta_def_of_ne_zero hs00, h, zero_div])
    have hxi : riemannXi s0 ≠ 0 := by
      intro h
      have h2 := two_mul_riemannXi hs00 hs01
      rw [h, mul_zero] at h2
      exact mul_ne_zero (mul_ne_zero hs00 (sub_ne_zero.mpr hs01)) hcz h2.symm
    have hs2 : (1 / √2 : ℝ) * √2 = 1 := by rw [one_div, inv_mul_cancel₀ hsq]
    have hr : (1 / √2 : ℝ) * (-(((k + 1 : ℕ) : ℝ) * √2)) + 1 = -(k : ℝ) := by
      push_cast
      linear_combination (-((k : ℝ) + 1)) * hs2
    have hB : ((1 / √2 : ℝ) : ℂ) * s0 + 1 = -(k : ℂ) := by
      rw [hs0]
      exact_mod_cast hr
    have hAd : Differentiable ℂ fun s => (2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s) ^ 128 *
        X.Λ s * ((X.L : ℝ) : ℂ) ^ (-s) :=
      ((((differentiable_const _).mul differentiable_riemannXi).pow 128).mul X.entire).mul
        (Selberg.differentiable_cpow_neg X.L_pos)
    have hA0 : (2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s0) ^ 128 * X.Λ s0 *
        ((X.L : ℝ) : ℂ) ^ (-s0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hxi))
        (hΛ s0 (hre.trans (by norm_num)).ne)) (cpow_ofReal_ne_zero X.L_pos _)
    have hBa : AnalyticAt ℂ (fun s => (Gamma (((1 / √2 : ℝ) : ℂ) * s + 1))⁻¹) s0 :=
      (Selberg.differentiable_inv_gamma _ 1).analyticAt s0
    have hB1 := analyticOrderAt_inv_gamma_affine hc0 k hB
    have he : X.continuation = fun s => (2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s) ^ 128 *
        X.Λ s * ((X.L : ℝ) : ℂ) ^ (-s) * (Gamma (((1 / √2 : ℝ) : ℂ) * s + 1))⁻¹ ^ 128 :=
      funext fun _ => rfl
    have e1 : analyticOrderAt (fun s => (2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s) ^ 128 *
        X.Λ s * ((X.L : ℝ) : ℂ) ^ (-s) * (Gamma (((1 / √2 : ℝ) : ℂ) * s + 1))⁻¹ ^ 128) s0 =
        analyticOrderAt (fun s => (2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s) ^ 128 *
          X.Λ s * ((X.L : ℝ) : ℂ) ^ (-s)) s0 +
        analyticOrderAt (fun s => (Gamma (((1 / √2 : ℝ) : ℂ) * s + 1))⁻¹ ^ 128) s0 :=
      analyticOrderAt_fun_mul (hAd.analyticAt s0) (hBa.pow 128)
    have e2 : analyticOrderAt (fun s => (Gamma (((1 / √2 : ℝ) : ℂ) * s + 1))⁻¹ ^ 128) s0 =
        128 • analyticOrderAt (fun s => (Gamma (((1 / √2 : ℝ) : ℂ) * s + 1))⁻¹) s0 :=
      analyticOrderAt_pow hBa 128
    have z1 : analyticOrderAt (fun s => (2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s) ^ 128 *
        X.Λ s * ((X.L : ℝ) : ℂ) ^ (-s)) s0 = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hA0)
    rw [analyticOrderNatAt, he, e1, e2, hB1, z1]
    simp
  · simp only [AuxiliaryLFunction.continuation]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (hΛ 1 (by norm_num)))
      (cpow_ofReal_ne_zero X.L_pos _)) (pow_ne_zero _ (inv_ne_zero ?_))
    · rw [hxi1]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hc0) (by norm_num)
    · refine Complex.Gamma_ne_zero_of_re_pos ?_
      rw [mul_one, add_re, ofReal_re, one_re]
      linarith [inv_sqrt_two_pos]
  · simp only [AuxiliaryLFunction.continuation]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (hΛ 0 (by norm_num)))
      (cpow_ofReal_ne_zero X.L_pos _)) (pow_ne_zero _ (inv_ne_zero ?_))
    · rw [hxi0]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hc0) (by norm_num)
    · rw [mul_zero, zero_add, Complex.Gamma_one]
      exact one_ne_zero

theorem cor_exact_orders : ∃ (F : ArithmeticFunction ℂ) (G : GammaFactor) (g : ℂ → ℂ),
    SelbergClass F ∧ G.r = 128 ∧ (∀ j, G.lambda j = 1 / √2 ∧ G.mu j = 0) ∧ G.omega = 1 ∧
    HasFunctionalEquation F G 128 g ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ) ∧
    (∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ))) ∧
    (∀ n : ℕ, 0 < n → analyticOrderNatAt g ((-(n * √2) : ℝ) : ℂ) = 128) ∧
    g 1 ≠ 0 ∧ g 0 ≠ 0 ∧
    ∃ e : ℂ → ℕ, (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      analyticOrderNatAt g ρ = 128 * analyticOrderNatAt riemannZeta ρ + e ρ ∧ e ρ ≤ 1 ∧
        (e ρ = 1 → ρ.re = 1 / 2)) ∧
      {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ e ρ = 1}.Infinite := by
  obtain ⟨X, hz, hinf⟩ := exists_aux_simple_zeros
  obtain ⟨hn, hg1, hg0⟩ := aux_exact_orders X hz
  refine ⟨X.function, X.gammaFactor, X.continuation, X.selbergClass_function, rfl,
    fun _ => ⟨rfl, rfl⟩, rfl, X.hasFunctionalEquation,
    fun _ _ h1 h2 => X.le_analyticOrderNatAt h1 h2, fun _ hs => X.continuation_eq_zero_iff hs,
    hn, hg1, hg0, analyticOrderNatAt X.Λ, fun ρ h1 h2 => ?_, hinf.mono fun ρ hρ => ?_⟩
  · have h1' : ρ ≠ 1 := ne_one_of_re_ne h2.ne
    have hord := aux_order_eq X h1 h1'
    have htop := analyticOrderAt_ne_top X.selbergClass_function X.hasFunctionalEquation ρ
    rw [hord] at htop
    have ht1 : 128 • analyticOrderAt riemannZeta ρ ≠ ⊤ := fun h => htop (by rw [h, top_add])
    have ht2 : analyticOrderAt X.Λ ρ ≠ ⊤ := fun h => htop (by rw [h, add_top])
    have hΛo := aux_orderNat_eq X hz ρ
    refine ⟨?_, ?_, fun he => ?_⟩
    · simp only [analyticOrderNatAt]
      rw [hord, ENat.toNat_add ht1 ht2, nsmul_eq_mul, ENat.toNat_mul]
      simp
    · rw [hΛo]
      split_ifs <;> norm_num
    · by_cases h0 : X.Λ ρ = 0
      · exact (hz ρ h0).1
      · rw [hΛo, ite_eq_right h0] at he
        exact absurd he zero_ne_one
  · have h0 : X.Λ ρ = 0 := hρ
    have hre := (hz ρ h0).1
    refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_⟩
    rw [aux_orderNat_eq X hz ρ, ite_eq_left h0]

theorem mul_prime_pow (a b : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (a * b) (p ^ k) = ∑ i ∈ range (k + 1), a (p ^ i) * b (p ^ (k - i)) := by
  have h1 : (a * b) (p ^ k) = ∑ i ∈ (p ^ k).divisors, a i * b (p ^ k / i) := by
    rw [ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal (fun x y => a x * b y)
  rw [h1, Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  show a (p ^ i) * b (p ^ k / p ^ i) = a (p ^ i) * b (p ^ (k - i))
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hp.pos]

theorem hasSum_local_mul (a b : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) {z A B : ℂ}
    (ha : Summable fun k => ‖a (p ^ k) * z ^ k‖) (hb : Summable fun k => ‖b (p ^ k) * z ^ k‖)
    (hA : HasSum (fun k => a (p ^ k) * z ^ k) A) (hB : HasSum (fun k => b (p ^ k) * z ^ k) B) :
    HasSum (fun k => (a * b) (p ^ k) * z ^ k) (A * B) ∧
      Summable fun k => ‖(a * b) (p ^ k) * z ^ k‖ := by
  have key : ∀ n, ∑ i ∈ range (n + 1), a (p ^ i) * z ^ i * (b (p ^ (n - i)) * z ^ (n - i)) =
      (a * b) (p ^ n) * z ^ n := by
    intro n
    rw [mul_prime_pow a b hp n, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show z ^ n = z ^ i * z ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le hi']]
    ring
  have h1 := hasSum_sum_range_mul_of_summable_norm ha hb
  have h2 := summable_norm_sum_mul_range_of_summable_norm ha hb
  rw [hA.tsum_eq, hB.tsum_eq] at h1
  simp only [key] at h1 h2
  exact ⟨h1, h2⟩

theorem hasSum_local_one {p : ℕ} (hp : p.Prime) (z : ℂ) :
    HasSum (fun k => (1 : ArithmeticFunction ℂ) (p ^ k) * z ^ k) 1 ∧
      Summable fun k => ‖(1 : ArithmeticFunction ℂ) (p ^ k) * z ^ k‖ := by
  have h0 : ∀ k, k ≠ 0 → (1 : ArithmeticFunction ℂ) (p ^ k) * z ^ k = 0 := fun k hk => by
    rw [ArithmeticFunction.one_apply_ne (one_lt_pow₀ hp.one_lt hk).ne', zero_mul]
  have h1 : HasSum (fun k => (1 : ArithmeticFunction ℂ) (p ^ k) * z ^ k)
      ((1 : ArithmeticFunction ℂ) (p ^ 0) * z ^ 0) := hasSum_single 0 h0
  have hf0 : (1 : ArithmeticFunction ℂ) (p ^ 0) * z ^ 0 = 1 := by simp
  rw [hf0] at h1
  refine ⟨h1, ?_⟩
  have h2 : HasSum (fun k => ‖(1 : ArithmeticFunction ℂ) (p ^ k) * z ^ k‖)
      ‖(1 : ArithmeticFunction ℂ) (p ^ 0) * z ^ 0‖ :=
    hasSum_single 0 fun k hk => by rw [h0 k hk, norm_zero]
  exact h2.summable

theorem hasSum_local_cmult (c : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖c p * z‖ < 1) :
    HasSum (fun k => Selberg.cmult c (p ^ k) * z ^ k) (1 - c p * z)⁻¹ ∧
      Summable fun k => ‖Selberg.cmult c (p ^ k) * z ^ k‖ := by
  have e : ∀ k, Selberg.cmult c (p ^ k) * z ^ k = (c p * z) ^ k := fun k => by
    rw [Selberg.cmult_prime_pow c hp k, mul_pow]
  simp only [e, norm_pow]
  exact ⟨hasSum_geometric_of_norm_lt_one hz, summable_geometric_of_lt_one (norm_nonneg _) hz⟩

theorem hasSum_local_zeta_pow (n : ℕ) {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => ((ζ : ArithmeticFunction ℂ) ^ n) (p ^ k) * z ^ k) ((1 - z)⁻¹ ^ n) ∧
      Summable fun k => ‖((ζ : ArithmeticFunction ℂ) ^ n) (p ^ k) * z ^ k‖ := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact hasSum_local_one hp z
  | succ n ih =>
    have hz' : ‖(fun _ => (1 : ℂ)) p * z‖ < 1 := by simpa using hz
    obtain ⟨h1, h2⟩ := hasSum_local_cmult (fun _ => (1 : ℂ)) hp hz'
    rw [← zeta_eq_cmult] at h1 h2
    have h1' : HasSum (fun k => (ζ : ArithmeticFunction ℂ) (p ^ k) * z ^ k) (1 - z)⁻¹ := by
      simpa only [one_mul] using h1
    rw [pow_succ, pow_succ]
    exact hasSum_local_mul _ _ hp ih.2 h2 ih.1 h1'

theorem aux_local_factor (X : AuxiliaryLFunction) {p : ℕ} (hp : p.Prime) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun k => X.function (p ^ k) * z ^ k)
        (((1 - z) ^ 128)⁻¹ * (1 - (X.t p : ℂ) * z)⁻¹) ∧
      Summable fun k => ‖X.function (p ^ k) * z ^ k‖ := by
  have hz' : ‖(X.t p : ℂ) * z‖ < 1 := by
    rw [norm_mul]
    calc ‖(X.t p : ℂ)‖ * ‖z‖ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (X.coeff_norm p hp) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hz
  obtain ⟨h1, h2⟩ := hasSum_local_zeta_pow 128 hp hz
  obtain ⟨h3, h4⟩ := hasSum_local_cmult (fun q => (X.t q : ℂ)) hp hz'
  rw [← inv_pow]
  exact hasSum_local_mul _ _ hp h2 h4 h1 h3

theorem aux_euler_factor (X : AuxiliaryLFunction) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 < s.re) :
    HasSum (fun k => X.function (p ^ k) * ((p : ℂ) ^ (-s)) ^ k)
      (((1 - (p : ℂ) ^ (-s)) ^ 128)⁻¹ * (1 - (X.t p : ℂ) * (p : ℂ) ^ (-s))⁻¹) := by
  have hz : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  exact (aux_local_factor X hp hz).1
theorem exists_aux_prime_bound : ∃ X : AuxiliaryLFunction,
    (∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) ∧ {s | X.Λ s = 0}.Infinite ∧
    ∃ C : ℝ, ∀ p : ℕ, p.Prime → |X.t p| ≤ C * (Real.log p * (p : ℝ) ^ (-(3 / 8) : ℝ)) := by
  set P := kernelParams
  obtain ⟨C, hC, hlow⟩ := re_logDeriv_gammaRatio_ge
  obtain ⟨CH, hCH, ⟨K⟩⟩ := Selberg.Reflection.kernel_zeta (X := Selberg.chars0)
    (fun _ _ => rfl) (fun _ => rfl) (σ₀ := 3 / 4 - P.θ)
    (by show (1 : ℝ) / 2 < 3 / 4 - 1 / 8; norm_num)
  obtain ⟨hη0, H⟩ := Selberg.Reflection.prop_rh P CH 0 hCH le_rfl P.ts_pos.le (by norm_num)
  have hev := Selberg.Artin.gammaGen P (by show (1 : ℝ) / 8 < 1 / 2; norm_num) (D := 32)
    (A := 0) (by show (1 : ℝ) < (32 - 2 * (1 / 8)) * (1 / 8); norm_num)
    (by show (0 : ℝ) < (32 - 2 * (1 / 8)) * (1 / 8); norm_num) hC Selberg.chars0
    (fun _ => rfl) (fun _ _ => (hasSum_fintype _).summable) hη0 (Selberg.Reflection.lstar P 0)
  obtain ⟨L, hL, hL1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨Γ, hG, hω, hℓ, -, hl, hη, -⟩ := hL (fun _ => 1) (fun _ => norm_one)
    (fun _ => (map_one _).symm) (fun _ => gammaRatio L)
    (fun _ _ hs => ⟨differentiableAt_gammaRatio hL0 hs, gammaRatio_ne_zero hL0 hs⟩)
    (fun _ => rfl) (fun _ s => conj_gammaRatio hL0 s) (fun i s hs _ => by
      have hq : Selberg.chars0.q i = 1 := rfl
      rw [hq, Real.log_one, mul_zero, zero_add]
      have := hlow L hL1 s hs
      norm_num at this ⊢
      linarith)
  obtain ⟨tp, htp, Λ, hΛ⟩ := H Selberg.chars0 Γ (Selberg.powLocal P) K (fun _ => 0)
    (fun p => by simp) (fun _ t => hl () t) hη
  obtain ⟨hser, hent, hfe, hconj, hzero, hinf, hb1, hb2⟩ := hΛ ()
  set t : ℕ → ℝ := fun m => if h : m.Prime then tp ⟨m, h⟩ else 0 with ht
  have htp' : ∀ p : Nat.Primes, t p = tp p := fun p => by
    simp only [ht, dite_eq_left p.prop]
    rfl
  have hG' : Γ.G () = gammaRatio L := funext fun s => hG () s
  have hfe' : ∀ s, Λ () (1 - s) = Λ () s := fun s => by
    have := hfe (1 - s)
    rw [show Γ.ω () = 1 from hω (), one_mul, sub_sub_cancel] at this
    exact this
  have hlog : ∀ y : ℝ, Real.log (Selberg.chars0.q () * (L + |y|)) ≤
      Real.log (L * (2 + |y|)) := fun y => by
    have hq : Selberg.chars0.q () = 1 := rfl
    rw [hq, one_mul]
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg y])
  have hexp : ∀ y : ℝ, Real.exp (Selberg.Reflection.Cth P.θ + P.r * Γ.ℓ () y) ≤
      Real.exp (Selberg.Reflection.Cth P.θ + P.r * Real.log (L * (2 + |y|))) := fun y => by
    refine Real.exp_le_exp.mpr (add_le_add_right ?_ _)
    rw [hℓ]
    exact mul_le_mul_of_nonneg_left (hlog y) P.r_pos.le
  obtain ⟨M, hM, hGb⟩ := norm_gammaRatio_le hL0
  refine ⟨⟨L, hL1, t, Λ (), ?_, hent, ?_, ?_, hfe', ?_⟩, hzero, hinf, 2 / Real.pi * Γ.η,
    fun p hp => ?_⟩
  · intro p hp
    have := htp ⟨p, hp⟩
    simp only [ht, dite_eq_left hp]
    have hts : P.ts = 1 := rfl
    linarith [this.1.trans this.2]
  · refine Selberg.order_of_rh (Λ := Λ ()) (G := Γ.G ()) (θ := P.θ) (r := P.r)
      (C := Selberg.Reflection.Cth P.θ) (Q := L) (M := M) P.θ_lt P.r_pos.le hL0 hM
      (fun w hw => by rw [hG']; exact hGb w hw) hfe' (fun z hz => ?_) (fun z hz => ?_)
    · exact (hb1 z hz).trans (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))
    · exact (hb2 z hz).trans (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))
  · intro s hs
    have hs' : 1 / 2 + P.θ < s.re := by
      have : P.θ = 1 / 8 := rfl
      linarith
    obtain ⟨hsum, Fs, hprod, hΛs⟩ := hser s hs'
    rw [hΛs, hG']
    congr 1
    set f : Nat.Primes × ℕ → ℂ := fun x =>
      (((tp x.1 + 0) ^ (x.2 + 1) : ℝ) : ℂ) * (1 * (x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) /
        ((x.2 : ℂ) + 1) with hf
    have hfs : Summable f := Summable.of_norm hsum
    have h1 : HasSum (fun p : Nat.Primes => ∑' k, f (p, k)) (∑' x, f x) :=
      hfs.hasSum.prod_fiberwise fun p => (hfs.prod_factor p).hasSum
    have h2 := h1.cexp
    have hF : Fs = Complex.exp (∑' x, f x) := hprod.unique h2
    rw [hF, Selberg.cmult_lseries_exp (fun p hp => by
      simp only [ht, dite_eq_left hp, Complex.norm_real, Real.norm_eq_abs]
      have := htp ⟨p, hp⟩
      have hts : P.ts = 1 := rfl
      linarith [this.1.trans this.2]) hs, hfs.tsum_prod]
    congr 1
    refine tsum_congr fun p => tsum_congr fun k => ?_
    rw [hf, htp']
    have e : -(((k : ℂ) + 1) * s) = ((k + 1 : ℕ) : ℂ) * -s := by push_cast; ring
    rw [e, Complex.cpow_nat_mul]
    push_cast
    ring
  · intro s
    have := hconj (conj s)
    rw [Complex.conj_conj] at this
    exact this
  · have e : t p = tp ⟨p, hp⟩ := htp' ⟨p, hp⟩
    have hθ : P.θ - 1 / 2 = -(3 / 8 : ℝ) := by
      show (1 : ℝ) / 8 - 1 / 2 = _
      norm_num
    have h := (htp ⟨p, hp⟩).1
    rw [hθ] at h
    show |t p| ≤ _
    rw [e]
    exact h


theorem aux_reflection : ∀ᶠ L : ℕ in atTop, ∃ (tp : Nat.Primes → ℝ) (Λ : ℂ → ℂ),
    (∀ s : ℂ, 1 / 2 + kernelParams.θ < s.re →
      Summable (fun x : Nat.Primes × ℕ =>
        ‖((Selberg.powLocal kernelParams).s x.1 (x.2 + 1) (tp x.1 + 0) : ℂ) *
          (Selberg.chars0.val () x.1 * (x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) / ((x.2 : ℂ) + 1)‖) ∧
      ∃ Fs : ℂ, HasProd (fun p => Selberg.Reflection.Lfac (Selberg.powLocal kernelParams) p
        (tp p + 0) (Selberg.chars0.val () p * (p : ℂ) ^ (-s))) Fs ∧
        Λ s = gammaRatio L s * Fs) ∧
    Differentiable ℂ Λ ∧ (∀ s, Λ s = Λ (1 - s)) ∧ (∀ s, Λ s = conj (Λ (conj s))) ∧
    (∀ s, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0) ∧ {s | Λ s = 0}.Infinite ∧
    (∀ z : ℂ, |z.re| ≤ kernelParams.θ / 2 → ‖Λ (1 / 2 + z)‖ ≤
      Real.exp (Selberg.Reflection.Cth kernelParams.θ + kernelParams.r *
        Real.log (Selberg.chars0.q () * (L + |z.im|))) *
        (‖gammaRatio L (1 / 2 + z)‖ + ‖gammaRatio L (1 / 2 - conj z)‖)) ∧
    (∀ z : ℂ, kernelParams.θ / 2 ≤ z.re → ‖Λ (1 / 2 + z)‖ ≤
      Real.exp (Selberg.Reflection.Cth kernelParams.θ + kernelParams.r *
        Real.log (Selberg.chars0.q () * (L + |z.im|))) * ‖gammaRatio L (1 / 2 + z)‖) ∧
    Selberg.FiniteOrder Λ := by
  set P := kernelParams
  obtain ⟨C, hC, hlow⟩ := re_logDeriv_gammaRatio_ge
  obtain ⟨CH, hCH, ⟨K⟩⟩ := Selberg.Reflection.kernel_zeta (X := Selberg.chars0)
    (fun _ _ => rfl) (fun _ => rfl) (σ₀ := 3 / 4 - P.θ)
    (by show (1 : ℝ) / 2 < 3 / 4 - 1 / 8; norm_num)
  obtain ⟨hη0, H⟩ := Selberg.Reflection.prop_rh P CH 0 hCH le_rfl P.ts_pos.le (by norm_num)
  have hev := Selberg.Artin.gammaGen P (by show (1 : ℝ) / 8 < 1 / 2; norm_num) (D := 32)
    (A := 0) (by show (1 : ℝ) < (32 - 2 * (1 / 8)) * (1 / 8); norm_num)
    (by show (0 : ℝ) < (32 - 2 * (1 / 8)) * (1 / 8); norm_num) hC Selberg.chars0
    (fun _ => rfl) (fun _ _ => (hasSum_fintype _).summable) hη0 (Selberg.Reflection.lstar P 0)
  filter_upwards [hev, eventually_ge_atTop 1] with L hL hL1
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨Γ, hG, hω, hℓ, -, hl, hη, -⟩ := hL (fun _ => 1) (fun _ => norm_one)
    (fun _ => (map_one _).symm) (fun _ => gammaRatio L)
    (fun _ _ hs => ⟨differentiableAt_gammaRatio hL0 hs, gammaRatio_ne_zero hL0 hs⟩)
    (fun _ => rfl) (fun _ s => conj_gammaRatio hL0 s) (fun i s hs _ => by
      have hq : Selberg.chars0.q i = 1 := rfl
      rw [hq, Real.log_one, mul_zero, zero_add]
      have := hlow L hL1 s hs
      norm_num at this ⊢
      linarith)
  obtain ⟨tp, -, Λ, hΛ⟩ := H Selberg.chars0 Γ (Selberg.powLocal P) K (fun _ => 0)
    (fun p => by simp) (fun _ t => hl () t) hη
  obtain ⟨hser, hent, hfe, hconj, hzero, hinf, hb1, hb2⟩ := hΛ ()
  have hG' : Γ.G () = gammaRatio L := funext fun s => hG () s
  have hfe' : ∀ s, Λ () (1 - s) = Λ () s := fun s => by
    have := hfe (1 - s)
    rw [show Γ.ω () = 1 from hω (), one_mul, sub_sub_cancel] at this
    exact this
  have hlog : ∀ y : ℝ, Real.log (Selberg.chars0.q () * (L + |y|)) ≤
      Real.log (L * (2 + |y|)) := fun y => by
    have hq : Selberg.chars0.q () = 1 := rfl
    rw [hq, one_mul]
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg y])
  have hexp : ∀ y : ℝ, Real.exp (Selberg.Reflection.Cth P.θ + P.r * Γ.ℓ () y) ≤
      Real.exp (Selberg.Reflection.Cth P.θ + P.r * Real.log (L * (2 + |y|))) := fun y => by
    refine Real.exp_le_exp.mpr (add_le_add_right ?_ _)
    rw [hℓ]
    exact mul_le_mul_of_nonneg_left (hlog y) P.r_pos.le
  obtain ⟨M, hM, hGb⟩ := norm_gammaRatio_le hL0
  refine ⟨tp, Λ (), fun s hs => ?_, hent, fun s => (hfe' s).symm, fun s => hconj s, hzero, hinf,
    fun z hz => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, Fs, h2, h3⟩ := hser s hs
    exact ⟨h1, Fs, h2, by rw [h3, hG']⟩
  · have h := hb1 z hz
    simp only [hℓ, hG'] at h
    exact h
  · have h := hb2 z hz
    simp only [hℓ, hG'] at h
    exact h
  · refine Selberg.order_of_rh (Λ := Λ ()) (G := Γ.G ()) (θ := P.θ) (r := P.r)
      (C := Selberg.Reflection.Cth P.θ) (Q := L) (M := M) P.θ_lt P.r_pos.le hL0 hM
      (fun w hw => by rw [hG']; exact hGb w hw) hfe' (fun z hz => ?_) (fun z hz => ?_)
    · exact (hb1 z hz).trans (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))
    · exact (hb2 z hz).trans (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))

end P0022
