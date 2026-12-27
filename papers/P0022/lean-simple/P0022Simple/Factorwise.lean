module

public import P0022Simple.Corollaries

public section

namespace P0022Simple

open Filter Finset B0072
open scoped ArithmeticFunction.zeta

theorem exists_index_frequently {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ → ℝ)
    (a : ℕ → ℝ → ℝ) (h : ∀ n, ∀ᶠ T in atTop, (Fintype.card ι : ℝ) * a n T ≤ ∑ i, u i T) :
    ∃ i, ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ᶠ T in atTop, a n T ≤ u i T := by
  have hstep : ∀ n, ∃ i, ∃ᶠ T in atTop, a n T ≤ u i T := by
    intro n
    by_contra hcon
    simp only [not_exists, Filter.not_frequently, not_le] at hcon
    obtain ⟨T, hT1, hT2⟩ := ((Filter.eventually_all.mpr hcon).and (h n)).exists
    have hlt := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hT1 i
    rw [sum_const, card_univ, nsmul_eq_mul] at hlt
    linarith
  choose f hf using hstep
  obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hset : (f ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hinf
  refine ⟨i₀, fun N => ?_⟩
  obtain ⟨n, hn, hnN⟩ := hset.exists_gt N
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
  refine ⟨n, hnN.le, ?_⟩
  rw [← hn]
  exact hf n

theorem le_mul_one_sub {K c : ℝ} (hc : c < K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c ≤ K * (1 - 1 / ((n : ℝ) + 2)) := by
  refine ⟨⌈K / (K - c)⌉₊, fun n hn => ?_⟩
  have hδ : 0 < K - c := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : K / (K - c) < (n : ℝ) + 2 := by
    have h2 := Nat.le_ceil (K / (K - c))
    have h3 : (⌈K / (K - c)⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_lt_iff₀ hδ] at h1
  have h4 : K / ((n : ℝ) + 2) ≤ K - c := by
    rw [div_le_iff₀ hn2, mul_comm (K - c)]
    exact h1.le
  have h5 : K * (1 - 1 / ((n : ℝ) + 2)) = K - K / ((n : ℝ) + 2) := by ring
  linarith

noncomputable def orderWeight (m : ℕ) : ℝ := if 2 ≤ m then min 1 ((m : ℝ) / 39) else 0

theorem orderWeight_nonneg (m : ℕ) : 0 ≤ orderWeight m := by
  unfold orderWeight
  split_ifs
  · exact le_min zero_le_one (by positivity)
  · exact le_rfl

theorem orderWeight_le_one (m : ℕ) : orderWeight m ≤ if 2 ≤ m then 1 else 0 := by
  unfold orderWeight
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem orderWeight_le_div (m : ℕ) : orderWeight m ≤ if 2 ≤ m then (m : ℝ) / 39 else 0 := by
  unfold orderWeight
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem one_le_sum_orderWeight {r : ℕ} (m : Fin r → ℕ)
    (h : 39 ≤ ∑ i ∈ univ with 2 ≤ m i, m i) : 1 ≤ ∑ i, orderWeight (m i) := by
  by_cases hex : ∃ i, 39 ≤ m i
  · obtain ⟨i, hi⟩ := hex
    have h1 : orderWeight (m i) = 1 := by
      unfold orderWeight
      rw [ite_eq_left (show 2 ≤ m i by omega)]
      refine min_eq_left ?_
      rw [le_div_iff₀ (by norm_num)]
      have h2 : (39 : ℝ) ≤ m i := by exact_mod_cast hi
      linarith
    rw [← h1]
    exact single_le_sum (fun j _ => orderWeight_nonneg (m j)) (mem_univ i)
  · simp only [not_exists, not_le] at hex
    have h1 : ∀ i, orderWeight (m i) = if 2 ≤ m i then (m i : ℝ) / 39 else 0 := by
      intro i
      unfold orderWeight
      split_ifs
      · refine min_eq_right ?_
        rw [div_le_iff₀ (by norm_num)]
        have h2 : (m i : ℝ) < 39 := by exact_mod_cast hex i
        linarith
      · rfl
    rw [sum_congr rfl fun i _ => h1 i, ← sum_filter, ← sum_div, le_div_iff₀ (by norm_num),
      one_mul]
    exact_mod_cast h

theorem ite_orderWeight_le (p : Prop) [Decidable p] (m : ℕ) :
    (if p then orderWeight m else 0) ≤ if p ∧ 2 ≤ m then (1 : ℝ) else 0 := by
  have h := orderWeight_le_one m
  by_cases hp : p
  · by_cases hm : 2 ≤ m
    · rw [ite_eq_left hp, ite_eq_left ⟨hp, hm⟩]
      rwa [ite_eq_left hm] at h
    · rw [ite_eq_left hp, ite_eq_right fun h' => hm h'.2]
      rwa [ite_eq_right hm] at h
  · rw [ite_eq_right hp, ite_eq_right fun h' => hp h'.1]

theorem ite_orderWeight_le_div (p : Prop) [Decidable p] (m : ℕ) :
    (if p then orderWeight m else 0) ≤ if 2 ≤ m then (m : ℝ) / 39 else 0 := by
  have h := orderWeight_le_div m
  by_cases hp : p
  · rwa [ite_eq_left hp]
  · rw [ite_eq_right hp]
    split_ifs
    · positivity
    · exact le_rfl

theorem eq_zero_of_two_le_order {g : ℂ → ℂ} (hg : Differentiable ℂ g) {ρ : ℂ}
    (h : 2 ≤ analyticOrderNatAt g ρ) : g ρ = 0 := by
  by_contra hne
  have h0 := (hg.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne
  rw [analyticOrderNatAt, h0] at h
  simp at h

theorem cor_B_one : ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    (∀ c : ℝ, c < 13 / (60 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ)) ∧
    2 < Selberg.degree P ∧ Irrational (Selberg.degree P) ∧
    (∀ (G' : GammaFactor) (m' : ℕ) (g' : ℂ → ℂ), HasFunctionalEquation P G' m' g' →
      ∀ s : ℂ, s.re < 0 → g' s = 0 → ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)) ∧
    (∀ (G' : GammaFactor) (m' : ℕ) (g' : ℂ → ℂ), HasFunctionalEquation P G' m' g' →
      ∀ j, ∃ k a : ℕ, 0 < k ∧ G'.lambda j = 1 / (k * √2) ∧ G'.mu j = a / k) ∧
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ 2 ≤ analyticOrderNatAt g ρ}.Infinite := by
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
  have hgrow : ∀ n : ℕ, ∀ᶠ T in atTop, (Fintype.card (Fin r) : ℝ) *
      (13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T) ≤
      ∑ i, ∑ ρ ∈ (zetaZeros_finite T).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
        (analyticOrderNatAt (gP i) ρ : ℝ) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hε1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    filter_upwards [B0095.eventually_zeroCount_ge hε, eventually_ge_atTop (1 : ℝ)] with T hT hT1
    rw [Fintype.card_fin]
    have hTL : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT1)
    have hK : 0 ≤ 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) :=
      mul_nonneg (by positivity) (by linarith)
    have ha : 0 ≤ 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T := by
      rw [mul_assoc _ T]
      exact mul_nonneg hK hTL
    have h90 := mul_le_mul_of_nonneg_right hrR ha
    have hk : 90 * (13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T) =
        39 * ((1 - 1 / ((n : ℝ) + 2)) * (T / (2 * Real.pi)) * Real.log T) := by ring
    have hNT := hN T
    linarith
  have key : ∃ i : Fin r, ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ᶠ T in atTop,
      13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T ≤
        ∑ ρ ∈ (zetaZeros_finite T).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
          (analyticOrderNatAt (gP i) ρ : ℝ) :=
    exists_index_frequently (fun i T => ∑ ρ ∈ (zetaZeros_finite T).toFinset with
      2 ≤ analyticOrderNatAt (gP i) ρ, (analyticOrderNatAt (gP i) ρ : ℝ))
      (fun n T => 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T) hgrow
  obtain ⟨i₀, hi₀⟩ := key
  have hc0 : SelbergClass (∏ l ∈ univ.erase i₀, P l) :=
    (selbergClass_iff _).mpr
      (Selberg.SelbergClass.prod _ fun l => (selbergClass_iff _).mp (hPS l))
  have hFi : F = P i₀ * ∏ l ∈ univ.erase i₀, P l := by
    rw [mul_prod_erase univ P (mem_univ i₀), hprod]
  obtain ⟨hd, hirr, hzz, -⟩ := cor_factor_shape hFE htriv (hPS i₀) hc0 hFi (hPP i₀).2.1
  have hfreq : ∀ c : ℝ, c < 13 / (60 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        2 ≤ analyticOrderNatAt (gP i₀) ρ), (analyticOrderNatAt (gP i₀) ρ : ℝ) := by
    intro c hc
    obtain ⟨N, hN'⟩ := le_mul_one_sub hc
    obtain ⟨n, hn, hfr⟩ := hi₀ N
    have h1 := hN' n hn
    refine (hfr.and_eventually (eventually_ge_atTop (1 : ℝ))).mono fun T hT => ?_
    obtain ⟨hT, hT1⟩ := hT
    rw [finsum_order_eq]
    have hTL : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT1)
    have h6 := mul_le_mul_of_nonneg_right h1 hTL
    calc c * T * Real.log T = c * (T * Real.log T) := by ring
      _ ≤ 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) := h6
      _ = 13 / (60 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * T * Real.log T := by ring
      _ ≤ _ := hT
  have hZ : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧
      2 ≤ analyticOrderNatAt (gP i₀) ρ}.Infinite := by
    intro hfin
    have hc1 : 1 / (60 * Real.pi) < 13 / (60 * Real.pi) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    obtain ⟨T, hT, hT2, hT3⟩ := ((hfreq _ hc1).and_eventually
      ((eventually_ge_atTop (60 * Real.pi *
        ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt (gP i₀) ρ : ℝ) + 2)).and
        (eventually_ge_atTop (2 : ℝ)))).exists
    have hle : ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        2 ≤ analyticOrderNatAt (gP i₀) ρ), (analyticOrderNatAt (gP i₀) ρ : ℝ) ≤
        ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt (gP i₀) ρ : ℝ) := by
      rw [finsum_order_eq]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
      intro ρ hρ
      obtain ⟨hρT, h2⟩ := mem_filter.mp hρ
      obtain ⟨h0, h3, -⟩ := (Set.Finite.mem_toFinset _).mp hρT
      exact (Set.Finite.mem_toFinset _).mpr ⟨h0, h3, h2⟩
    have hTpos : 0 < T := by linarith
    have hnl : T - 1 ≤ T * Real.log T := by
      have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hTpos) hTpos.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hTpos.ne'] at h1
      exact h1
    have h4 := hT.trans hle
    rw [show 1 / (60 * Real.pi) * T * Real.log T = T * Real.log T / (60 * Real.pi) by ring,
      div_le_iff₀ (by positivity)] at h4
    nlinarith
  refine ⟨P i₀, mP i₀, gP i₀, hPP i₀, fun hζ => ?_, (hFEP i₀).1, (hFEP i₀).2.2.1, hfreq, hd,
    hirr, hzz, fun _ _ _ hFE' j => cor_factor_gamma hFE htriv (hPS i₀) hc0 hFi (hPP i₀).2.1 hFE' j,
    hZ⟩
  rw [hζ, degree_zeta] at hd
  norm_num at hd

theorem exists_factor_simple : ∃ (P : ArithmeticFunction ℂ) (G : GammaFactor) (m : ℕ)
    (g : ℂ → ℂ), IsPrimitive P ∧ P ≠ (ζ : ArithmeticFunction ℂ) ∧
    HasFunctionalEquation P G m g ∧
    ∀ c c' : ℝ, c < 1 / (270 * Real.pi) → c' < 13 / (90 * Real.pi) → ∃ᶠ T in atTop,
      c * T * Real.log T ≤ ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ) ∧
      c' * T * Real.log T ≤
        ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
          (analyticOrderNatAt g ρ : ℝ) := by
  obtain ⟨F, G, _g, hF, hr, hl, -, hFE, hord, htriv⟩ := selberg_function_with_zeta_zeros
  have hl' : ∀ j, G.lambda j = 1 / √2 := fun j => (hl j).1
  obtain ⟨r, P, hP, hprod⟩ := Selberg.Member.factors hF.member
  have hPP : ∀ i, IsPrimitive (P i) := fun i =>
    (isPrimitive_iff _).mpr ((Selberg.primitive_iff_selbergClass _).mp (hP i))
  have hPS : ∀ i, SelbergClass (P i) := fun i => (hPP i).1
  choose GP mP gP hFEP using fun i => (hPS i).2.2.2
  have hrle := cor_factor_count hF hr hl' hFE htriv hPP hprod
  have hπ := Real.pi_pos
  have hrR : (r : ℝ) ≤ 90 := by exact_mod_cast hrle
  have hpt : ∀ T : ℝ, ∀ ρ ∈ (zetaZeros_finite T).toFinset.filter
      (fun ρ => analyticOrderNatAt riemannZeta ρ = 1),
      1 ≤ ∑ i, orderWeight (analyticOrderNatAt (gP i) ρ) := by
    intro T ρ hρ
    obtain ⟨hρT, hs⟩ := mem_filter.mp hρ
    obtain ⟨h0, h3, -⟩ := (Set.Finite.mem_toFinset _).mp hρT
    obtain ⟨h1, h2⟩ := re_pos_of_riemannZeta_eq_zero h0 h3.ne'
    have hk := order_le_sum_large_orders hF hr hl' hFE hord htriv hPP hprod hFEP h0 h1 h2
      (ne_one_of_im_ne h3.ne')
    rw [hs, mul_one] at hk
    exact one_le_sum_orderWeight (fun i => analyticOrderNatAt (gP i) ρ) hk
  have hsumW : ∀ T : ℝ, ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderNatAt riemannZeta ρ = 1}.ncard : ℝ) ≤
      ∑ i, ∑ ρ ∈ (zetaZeros_finite T).toFinset with analyticOrderNatAt riemannZeta ρ = 1,
        orderWeight (analyticOrderNatAt (gP i) ρ) := by
    intro T
    rw [B0095.ncard_simple_eq, sum_comm, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_le_sum fun ρ hρ => hpt T ρ hρ
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨T, hT1, hT2⟩ :=
      ((thm_D (1 / 2) (by norm_num)).and (eventually_ge_atTop (3 : ℝ))).exists
    have h1 := hsumW T
    simp only [univ_eq_empty, sum_empty] at h1
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    have hT0 : 0 < T := by linarith
    have hpos : 0 < 1 / 2 * (T / (2 * Real.pi)) * Real.log T :=
      mul_pos (mul_pos (by norm_num) (div_pos hT0 (by positivity))) hlog
    linarith
  have hne : Nonempty (Fin r) := ⟨⟨0, hrpos⟩⟩
  have hgrow : ∀ n : ℕ, ∀ᶠ T in atTop, (Fintype.card (Fin r) : ℝ) *
      ((1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) / (270 * Real.pi)) ≤
      ∑ i, ∑ ρ ∈ (zetaZeros_finite T).toFinset with analyticOrderNatAt riemannZeta ρ = 1,
        orderWeight (analyticOrderNatAt (gP i) ρ) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hε1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hε0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hκ : 2 / 3 * (1 - 1 / ((n : ℝ) + 2)) < 2 / 3 := by linarith
    filter_upwards [thm_D _ hκ, eventually_ge_atTop (1 : ℝ)] with T hT hT1
    rw [Fintype.card_fin]
    have hTL : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT1)
    have ha : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) / (270 * Real.pi) :=
      div_nonneg (mul_nonneg (by linarith) hTL) (by positivity)
    have h90 := mul_le_mul_of_nonneg_right hrR ha
    have hk : 90 * ((1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) / (270 * Real.pi)) =
        2 / 3 * (1 - 1 / ((n : ℝ) + 2)) * (T / (2 * Real.pi)) * Real.log T := by ring
    have hST := hsumW T
    linarith
  have key : ∃ i : Fin r, ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ᶠ T in atTop,
      (1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) / (270 * Real.pi) ≤
        ∑ ρ ∈ (zetaZeros_finite T).toFinset with analyticOrderNatAt riemannZeta ρ = 1,
          orderWeight (analyticOrderNatAt (gP i) ρ) :=
    exists_index_frequently (fun i T => ∑ ρ ∈ (zetaZeros_finite T).toFinset with
      analyticOrderNatAt riemannZeta ρ = 1, orderWeight (analyticOrderNatAt (gP i) ρ))
      (fun n T => (1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) / (270 * Real.pi)) hgrow
  obtain ⟨i₀, hi₀⟩ := key
  have hc0 : SelbergClass (∏ l ∈ univ.erase i₀, P l) :=
    (selbergClass_iff _).mpr
      (Selberg.SelbergClass.prod _ fun l => (selbergClass_iff _).mp (hPS l))
  have hFi : F = P i₀ * ∏ l ∈ univ.erase i₀, P l := by
    rw [mul_prod_erase univ P (mem_univ i₀), hprod]
  refine ⟨P i₀, GP i₀, mP i₀, gP i₀, hPP i₀, fun hζ => ?_, hFEP i₀, fun c c' hc hc' => ?_⟩
  · have hd := (cor_factor_shape hFE htriv (hPS i₀) hc0 hFi (hPP i₀).2.1).1
    rw [hζ, degree_zeta] at hd
    norm_num at hd
  obtain ⟨N1, hN1⟩ := le_mul_one_sub hc
  obtain ⟨N2, hN2⟩ := le_mul_one_sub hc'
  obtain ⟨n, hn, hfr⟩ := hi₀ (max N1 N2)
  have h1 := hN1 n (le_of_max_le_left hn)
  have h2 := hN2 n (le_of_max_le_right hn)
  refine (hfr.and_eventually (eventually_ge_atTop (1 : ℝ))).mono fun T hT => ?_
  obtain ⟨hW, hT1⟩ := hT
  have hTL : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT1)
  have hWN : ∑ ρ ∈ (zetaZeros_finite T).toFinset with analyticOrderNatAt riemannZeta ρ = 1,
      orderWeight (analyticOrderNatAt (gP i₀) ρ) ≤
      (((zetaZeros_finite T).toFinset.filter fun ρ => analyticOrderNatAt riemannZeta ρ = 1 ∧
        2 ≤ analyticOrderNatAt (gP i₀) ρ).card : ℝ) := by
    rw [← sum_boole, sum_filter]
    exact sum_le_sum fun ρ _ => ite_orderWeight_le _ _
  have hWS : ∑ ρ ∈ (zetaZeros_finite T).toFinset with analyticOrderNatAt riemannZeta ρ = 1,
      orderWeight (analyticOrderNatAt (gP i₀) ρ) ≤
      (∑ ρ ∈ (zetaZeros_finite T).toFinset with 2 ≤ analyticOrderNatAt (gP i₀) ρ,
        (analyticOrderNatAt (gP i₀) ρ : ℝ)) / 39 := by
    rw [sum_div, sum_filter, sum_filter]
    exact sum_le_sum fun ρ _ => ite_orderWeight_le_div _ _
  constructor
  · rw [B0095.ncard_simple_multiple_eq]
    have h6 := mul_le_mul_of_nonneg_right h1 hTL
    have e1 : 1 / (270 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) =
        (1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) / (270 * Real.pi) := by ring
    have e2 : c * T * Real.log T = c * (T * Real.log T) := by ring
    linarith
  · rw [finsum_order_eq]
    have h6 := mul_le_mul_of_nonneg_right h2 hTL
    have e1 : 13 / (90 * Real.pi) * (1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) =
        39 * ((1 - 1 / ((n : ℝ) + 2)) * (T * Real.log T) / (270 * Real.pi)) := by ring
    have e2 : c' * T * Real.log T = c' * (T * Real.log T) := by ring
    linarith

theorem cor_C_both : ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    ∀ c c' : ℝ, c < 1 / (270 * Real.pi) → c' < 13 / (90 * Real.pi) → ∃ᶠ T in atTop,
      c * T * Real.log T ≤ ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ) ∧
      c' * T * Real.log T ≤
        ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
          (analyticOrderNatAt g ρ : ℝ) := by
  obtain ⟨P, _G, m, g, h1, h2, h3, h4⟩ := exists_factor_simple
  exact ⟨P, m, g, h1, h2, h3.1, h3.2.2.1, h4⟩

theorem cor_C_shared : ∃ (P : ArithmeticFunction ℂ) (G : GammaFactor) (m : ℕ) (g : ℂ → ℂ),
    IsPrimitive P ∧ P ≠ (ζ : ArithmeticFunction ℂ) ∧ HasFunctionalEquation P G m g ∧
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ T in atTop, c * T * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ g ρ = 0}.ncard : ℝ) := by
  obtain ⟨P, G, m, g, h1, h2, h3, h4⟩ := exists_factor_simple
  have hπ := Real.pi_pos
  refine ⟨P, G, m, g, h1, h2, h3, 1 / (540 * Real.pi), by positivity, ?_⟩
  have hc : 1 / (540 * Real.pi) < 1 / (270 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine (h4 _ 0 hc (by positivity)).mono fun T hT => hT.1.trans ?_
  have hfin : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderNatAt riemannZeta ρ = 1 ∧ g ρ = 0}.Finite :=
    (zetaZeros_finite T).subset (by intro ρ hρ; exact ⟨hρ.1, hρ.2.1, hρ.2.2.1⟩)
  have hsub : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ} ⊆
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ g ρ = 0} := by
    intro ρ hρ
    exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, eq_zero_of_two_le_order h3.1 hρ.2.2.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

end P0022Simple
