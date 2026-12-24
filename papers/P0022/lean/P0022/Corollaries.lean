module

public import P0022.FunctionA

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

end P0022
