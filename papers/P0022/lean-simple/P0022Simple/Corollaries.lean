module

public import P0022Simple.Factors

public section

namespace P0022Simple

open Complex Filter Asymptotics B0072
open scoped ArithmeticFunction.zeta

theorem sum_orders_ge_two_mul_card (g : ℂ → ℂ) (T : ℝ) :
    2 * ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ) ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ) := by
  rw [B0095.ncard_simple_multiple_eq, B0072.finsum_order_eq]
  have hsub : (zetaZeros_finite T).toFinset.filter (fun ρ =>
      analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ) ⊆
      (zetaZeros_finite T).toFinset.filter (fun ρ => 2 ≤ analyticOrderNatAt g ρ) := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ ⊢
    exact ⟨hρ.1, hρ.2.2⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast (Finset.mem_filter.1 hρ).2.2

theorem cor_orders_of_count (g : ℂ → ℂ)
    (h : ∀ c : ℝ, c < 1 / (270 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ)) :
    ∀ c : ℝ, c < 1 / (135 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ) := by
  intro c hc
  have h1 : c * (135 * Real.pi) < 1 := (lt_div_iff₀ (by positivity)).1 hc
  have hc' : c / 2 < 1 / (270 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    have e : c / 2 * (270 * Real.pi) = c * (135 * Real.pi) := by ring
    linarith
  refine (h (c / 2) hc').mono fun T hT => ?_
  have h2 := sum_orders_ge_two_mul_card g T
  have e : c * T * Real.log T = 2 * (c / 2 * T * Real.log T) := by ring
  linarith

theorem not_isLittleO_of_frequently (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ T in atTop, c * T * Real.log T ≤ f T) :
    ¬ f =o[atTop] (fun T : ℝ => T * Real.log T) := by
  intro hO
  obtain ⟨T, hT1, hT2, hT3⟩ :=
    (h.and_eventually ((hO.def (half_pos hc)).and (eventually_ge_atTop (2 : ℝ)))).exists
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hTL : 0 < T * Real.log T := mul_pos (by linarith) hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hTL] at hT2
  have h3 := le_abs_self (f T)
  have e1 : c * T * Real.log T = c * (T * Real.log T) := by ring
  have e2 : c / 2 * (T * Real.log T) = c * (T * Real.log T) / 2 := by ring
  have h4 : 0 < c * (T * Real.log T) := mul_pos hc hTL
  linarith

theorem cor_not_isLittleO_of_count (g : ℂ → ℂ)
    (h : ∀ c : ℝ, c < 1 / (270 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ)) :
    ¬ (fun T : ℝ => ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ)) =o[atTop]
      (fun T : ℝ => T * Real.log T) := by
  have hπ := Real.pi_pos
  exact not_isLittleO_of_frequently _ (by positivity : (0 : ℝ) < 1 / (540 * Real.pi))
    (h _ (one_div_lt_one_div_of_lt (by positivity) (by linarith)))

theorem cor_orders_not_isLittleO_of_count (g : ℂ → ℂ)
    (h : ∀ c : ℝ, c < 1 / (270 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ)) :
    ¬ (fun T : ℝ => ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        2 ≤ analyticOrderNatAt g ρ), (analyticOrderNatAt g ρ : ℝ)) =o[atTop]
      (fun T : ℝ => T * Real.log T) := by
  have hπ := Real.pi_pos
  exact not_isLittleO_of_frequently _ (by positivity : (0 : ℝ) < 1 / (270 * Real.pi))
    (cor_orders_of_count g h _ (one_div_lt_one_div_of_lt (by positivity) (by linarith)))

theorem cor_C_trivial (g : ℂ → ℂ) {c T : ℝ} (hc : c ≤ 0) (hT : 1 ≤ T) :
    c * T * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ) := by
  have h1 : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT)
  have h2 : 0 ≤ (-c) * (T * Real.log T) := mul_nonneg (by linarith) h1
  have e : c * T * Real.log T = -((-c) * (T * Real.log T)) := by ring
  refine le_trans ?_ (Nat.cast_nonneg _)
  linarith

theorem cor_D_trivial {κ T : ℝ} (hκ : κ ≤ 0) (hT : 1 ≤ T) :
    κ * (T / (2 * Real.pi)) * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1}.ncard : ℝ) := by
  have h1 : 0 ≤ T / (2 * Real.pi) * Real.log T :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.log_nonneg hT)
  have h2 : 0 ≤ (-κ) * (T / (2 * Real.pi) * Real.log T) := mul_nonneg (by linarith) h1
  have e : κ * (T / (2 * Real.pi)) * Real.log T =
      -((-κ) * (T / (2 * Real.pi) * Real.log T)) := by ring
  refine le_trans ?_ (Nat.cast_nonneg _)
  linarith

theorem cor_orders_trivial (g : ℂ → ℂ) {c T : ℝ} (hc : c ≤ 0) (hT : 1 ≤ T) :
    c * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ) := by
  have h1 : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT)
  have h2 : 0 ≤ (-c) * (T * Real.log T) := mul_nonneg (by linarith) h1
  have e : c * T * Real.log T = -((-c) * (T * Real.log T)) := by ring
  refine le_trans ?_ (finsum_nonneg fun ρ => finsum_nonneg fun _ => Nat.cast_nonneg _)
  linarith

theorem cor_C :∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    (∀ c : ℝ, c < 1 / (270 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ)) ∧
    (∀ c : ℝ, c < 1 / (135 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ)) ∧
    ¬ (fun T : ℝ => ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ)) =o[atTop]
      (fun T : ℝ => T * Real.log T) ∧
    ¬ (fun T : ℝ => ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        2 ≤ analyticOrderNatAt g ρ), (analyticOrderNatAt g ρ : ℝ)) =o[atTop]
      (fun T : ℝ => T * Real.log T) := by
  obtain ⟨P, m, g, h1, h2, h3, h4, h5⟩ := thm_C
  exact ⟨P, m, g, h1, h2, h3, h4, h5, cor_orders_of_count g h5, cor_not_isLittleO_of_count g h5,
    cor_orders_not_isLittleO_of_count g h5⟩

open Finset in
theorem cor_orders_factor : ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    ∀ c : ℝ, c < 13 / (60 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ) := by
  obtain ⟨F, G, _g, hF, hr, hl, -, hFE, hord, htriv⟩ := selberg_function_with_zeta_zeros
  have hl' : ∀ j, G.lambda j = 1 / √2 := fun j => (hl j).1
  obtain ⟨r, P, hP, hprod⟩ := Selberg.Member.factors hF.member
  have hPP : ∀ i, IsPrimitive (P i) := fun i =>
    (isPrimitive_iff _).mpr ((Selberg.primitive_iff_selbergClass _).mp (hP i))
  have hPS : ∀ i, SelbergClass (P i) := fun i => (hPP i).1
  choose _GP mP gP hFEP using fun i => (hPS i).2.2.2
  have hrle := cor_factor_count hF hr hl' hFE htriv hPP hprod
  have hN := zeroCount_le_sum_large_orders hF hr hl' hFE hord htriv hPP hprod hFEP
  have hπ := Real.pi_pos
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨T, hT1, hT2⟩ := ((B0095.eventually_zeroCount_ge (by norm_num : (0 : ℝ) < 1 / 2)).and
      (eventually_ge_atTop (3 : ℝ))).exists
    have h1 := hN T
    simp only [univ_eq_empty, sum_empty] at h1
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    have hT0 : 0 < T := by linarith
    have hpos : 0 < (1 - 1 / 2) * (T / (2 * Real.pi)) * Real.log T :=
      mul_pos (mul_pos (by norm_num) (div_pos hT0 (by positivity))) hlog
    linarith
  have hne : Nonempty (Fin r) := ⟨⟨0, hrpos⟩⟩
  have hrR : (r : ℝ) ≤ 90 := by exact_mod_cast hrle
  have hkey : ∀ e T L : ℝ,
      90 * (13 / (60 * Real.pi) * e * T * L) = 39 * (e * (T / (2 * Real.pi)) * L) := by
    intro e T L
    ring
  have hstep : ∀ n : ℕ, ∃ i : Fin r, ∃ᶠ T in atTop,
      13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T ≤
        ∑ ρ ∈ (zetaZeros_finite T).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
          (analyticOrderNatAt (gP i) ρ : ℝ) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hε1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    by_contra hcon
    simp only [not_exists, Filter.not_frequently, not_le] at hcon
    obtain ⟨T, hT1, hT2, hT3⟩ := ((Filter.eventually_all.mpr hcon).and
      ((B0095.eventually_zeroCount_ge hε).and (eventually_ge_atTop (3 : ℝ)))).exists
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    have he : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
    have hy : 0 ≤ 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) he) (by linarith)) hlog.le
    have hlt := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hT1 i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have h90 := mul_le_mul_of_nonneg_right hrR hy
    have hk := hkey (1 - 1 / ((n : ℝ) + 2)) T (Real.log T)
    have hNT := hN T
    linarith
  choose f hf using hstep
  obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hset : (f ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hinf
  have hc0 : SelbergClass (∏ l ∈ univ.erase i₀, P l) :=
    (selbergClass_iff _).mpr
      (Selberg.SelbergClass.prod _ fun l => (selbergClass_iff _).mp (hPS l))
  have hFi : F = P i₀ * ∏ l ∈ univ.erase i₀, P l := by
    rw [mul_prod_erase univ P (mem_univ i₀), hprod]
  refine ⟨P i₀, mP i₀, gP i₀, hPP i₀, fun hζ => ?_, (hFEP i₀).1, (hFEP i₀).2.2.1, fun c hc => ?_⟩
  · have hd := (cor_factor_shape hFE htriv (hPS i₀) hc0 hFi (hPP i₀).2.1).1
    rw [hζ, degree_zeta] at hd
    norm_num at hd
  have hδ : 0 < 13 / (60 * Real.pi) - c := by linarith
  obtain ⟨n, hn, hnN⟩ := hset.exists_gt ⌈13 / (60 * Real.pi) / (13 / (60 * Real.pi) - c)⌉₊
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
  have hfn := hf n
  rw [hn] at hfn
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : 13 / (60 * Real.pi) / (13 / (60 * Real.pi) - c) < (n : ℝ) + 2 := by
    have h2 := Nat.le_ceil (13 / (60 * Real.pi) / (13 / (60 * Real.pi) - c))
    have h3 : (⌈13 / (60 * Real.pi) / (13 / (60 * Real.pi) - c)⌉₊ : ℝ) < n := by
      exact_mod_cast hnN
    linarith
  rw [div_lt_iff₀ hδ] at h1
  have h4 : 13 / (60 * Real.pi) / ((n : ℝ) + 2) ≤ 13 / (60 * Real.pi) - c := by
    rw [div_le_iff₀ hn2, mul_comm (13 / (60 * Real.pi) - c)]
    exact h1.le
  have h5 : 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) =
      13 / (60 * Real.pi) - 13 / (60 * Real.pi) / ((n : ℝ) + 2) := by ring
  have hc' : c ≤ 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) := by linarith
  refine (hfn.and_eventually (eventually_ge_atTop (1 : ℝ))).mono fun T hT => ?_
  obtain ⟨hT, hT1⟩ := hT
  rw [finsum_order_eq]
  have hTL : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT1)
  have h6 := mul_le_mul_of_nonneg_right hc' hTL
  calc c * T * Real.log T = c * (T * Real.log T) := by ring
    _ ≤ 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) := h6
    _ = 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T := by ring
    _ ≤ _ := hT

end P0022Simple
