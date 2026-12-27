module

public import P0022.Corollaries

public section

namespace P0022

open B0072 Complex Filter Finset Topology

theorem sum_geom_half (T : ℝ) (K : ℕ) :
    ∑ k ∈ range K, T / 2 ^ (k + 1) = T * (1 - 1 / 2 ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    field_simp
    ring

theorem sum_mul_geom_half_le (T : ℝ) (hT : 0 ≤ T) (K : ℕ) :
    ∑ k ∈ range K, T / 2 ^ (k + 1) * (k + 1) ≤ 2 * T := by
  have h : ∀ K : ℕ, ∑ k ∈ range K, T / 2 ^ (k + 1) * (k + 1) = T * (2 - (K + 2) / 2 ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h]
  have : 0 ≤ ((K : ℝ) + 2) / 2 ^ K := by positivity
  nlinarith

theorem eventually_ge_of_windows {N : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {a C T₀ ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε)
    (hw : ∀ t U : ℝ, T₀ ≤ t → 1 ≤ U → U ≤ t →
      a * U * Real.log t - C * (U + Real.log t) ≤ w t U)
    (hN : ∀ T : ℝ, 0 < T → ∀ K : ℕ,
      ∑ k ∈ range K, w (T / 2 ^ (k + 1)) (T / 2 ^ (k + 1) - 1) ≤ N T) :
    ∀ᶠ T in atTop, (1 - ε) * a * T * Real.log T ≤ N T := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hl2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set c : ℝ := a * (2 * Real.log 2 + K) + |C| * (1 + K) with hc
  have hc0 : 0 ≤ c :=
    add_nonneg (mul_nonneg ha.le (by linarith)) (mul_nonneg (abs_nonneg C) (by linarith))
  rw [eventually_atTop]
  refine ⟨max (2 ^ (K + 1) * (max T₀ 2)) (Real.exp (2 * c / (ε * a))), fun T hT => ?_⟩
  have hT1 : 2 ^ (K + 1) * (max T₀ 2) ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : Real.exp (2 * c / (ε * a)) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT1
  have hlogT : 2 * c / (ε * a) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT2
  have hT1' : 1 ≤ T := by
    have : (1 : ℝ) ≤ 2 ^ (K + 1) * max T₀ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ (K + 1) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ max T₀ 2 := le_trans (by norm_num) (le_max_right _ _)
      nlinarith
    linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1'
  set t : ℕ → ℝ := fun k => T / 2 ^ (k + 1) with htdef
  have htk : ∀ k ∈ range K, max T₀ 2 ≤ t k := by
    intro k hk
    have hk' : k + 1 ≤ K + 1 := by have := mem_range.mp hk; omega
    have hp : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (K + 1) := pow_le_pow_right₀ (by norm_num) hk'
    rw [htdef]
    simp only
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_max_right T₀ 2]
  have hbound : ∀ k ∈ range K, a * (t k - 1) * Real.log (t k) -
      C * ((t k - 1) + Real.log (t k)) ≤ w (t k) (t k - 1) := by
    intro k hk
    have h2 := htk k hk
    exact hw (t k) (t k - 1) (le_trans (le_max_left _ _) h2)
      (by linarith [le_max_right T₀ 2]) (by linarith)
  have hsum : ∑ k ∈ range K, w (t k) (t k - 1) ≤ N T := hN T hT0 K
  have hlogt : ∀ k ∈ range K, Real.log (t k) = Real.log T - (k + 1) * Real.log 2 := by
    intro k _
    simp only [htdef]
    rw [Real.log_div hT0.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hlogle : ∀ k ∈ range K, Real.log (t k) ≤ Real.log T := by
    intro k hk
    rw [hlogt k hk]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hlogt0 : ∀ k ∈ range K, 0 ≤ Real.log (t k) := fun k hk =>
    Real.log_nonneg (by linarith [htk k hk, le_max_right T₀ 2])
  have e1 : ∑ k ∈ range K, t k * Real.log (t k) =
      T * (1 - 1 / 2 ^ K) * Real.log T - Real.log 2 * ∑ k ∈ range K, t k * (k + 1) := by
    have h1 : ∀ k ∈ range K, t k * Real.log (t k) =
        t k * Real.log T - Real.log 2 * (t k * (k + 1)) := fun k hk => by
      rw [hlogt k hk]; ring
    rw [sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      show ∑ k ∈ range K, t k = T * (1 - 1 / 2 ^ K) from sum_geom_half T K]
  have e2 : ∑ k ∈ range K, t k * (k + 1) ≤ 2 * T := sum_mul_geom_half_le T hT0.le K
  have e3 : ∑ k ∈ range K, Real.log (t k) ≤ K * Real.log T := by
    calc ∑ k ∈ range K, Real.log (t k) ≤ ∑ k ∈ range K, Real.log T := sum_le_sum hlogle
      _ = K * Real.log T := by rw [sum_const, card_range, nsmul_eq_mul]
  have e4 : ∑ k ∈ range K, t k ≤ T := by
    rw [show ∑ k ∈ range K, t k = T * (1 - 1 / 2 ^ K) from sum_geom_half T K]
    have : 0 ≤ 1 / (2 : ℝ) ^ K := by positivity
    nlinarith
  have e5 : ∑ k ∈ range K, C * ((t k - 1) + Real.log (t k)) ≤ |C| * (T + K * Real.log T) := by
    calc ∑ k ∈ range K, C * ((t k - 1) + Real.log (t k))
        ≤ ∑ k ∈ range K, |C| * (t k + Real.log (t k)) := by
          refine sum_le_sum fun k hk => ?_
          have h0 : 0 ≤ (t k - 1) + Real.log (t k) := by
            linarith [htk k hk, le_max_right T₀ 2, hlogt0 k hk]
          calc C * ((t k - 1) + Real.log (t k)) ≤ |C| * ((t k - 1) + Real.log (t k)) :=
                mul_le_mul_of_nonneg_right (le_abs_self C) h0
            _ ≤ |C| * (t k + Real.log (t k)) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
      _ = |C| * (∑ k ∈ range K, t k + ∑ k ∈ range K, Real.log (t k)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ |C| * (T + K * Real.log T) :=
          mul_le_mul_of_nonneg_left (add_le_add e4 e3) (abs_nonneg C)
  have e6 : ∑ k ∈ range K, (a * (t k - 1) * Real.log (t k)) =
      a * (∑ k ∈ range K, t k * Real.log (t k) - ∑ k ∈ range K, Real.log (t k)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hmain : a * (T * (1 - 1 / 2 ^ K) * Real.log T - 2 * T * Real.log 2 -
      K * Real.log T) - |C| * (T + K * Real.log T) ≤
      ∑ k ∈ range K, (a * (t k - 1) * Real.log (t k) -
        C * ((t k - 1) + Real.log (t k))) := by
    rw [Finset.sum_sub_distrib, e6, e1]
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hl2) ha.le
    have h8 := mul_le_mul_of_nonneg_left e3 ha.le
    linarith
  have hfinal := le_trans (le_trans hmain (sum_le_sum hbound)) hsum
  have hKε : 1 / (2 : ℝ) ^ K ≤ ε / 2 := by
    rw [one_div, ← inv_pow]
    have : ((2 : ℝ)⁻¹) = 1 / 2 := by norm_num
    rw [this]
    exact hK.le
  have hKlog : (K : ℝ) * Real.log T ≤ K * T := by
    have := Real.log_le_sub_one_of_pos hT0
    nlinarith
  have hcT : a * (2 * T * Real.log 2 + K * Real.log T) + |C| * (T + K * Real.log T) ≤
      c * T := by
    have h1 : a * (2 * T * Real.log 2 + K * Real.log T) ≤ a * ((2 * Real.log 2 + K) * T) :=
      mul_le_mul_of_nonneg_left (by linarith [hKlog]) ha.le
    have h2 : |C| * (T + K * Real.log T) ≤ |C| * ((1 + K) * T) :=
      mul_le_mul_of_nonneg_left (by linarith [hKlog]) (abs_nonneg C)
    rw [hc]
    linarith
  have hεT : c * T ≤ ε / 2 * a * T * Real.log T := by
    have h1 : 2 * c ≤ ε * a * Real.log T := by
      rw [div_le_iff₀ (mul_pos hε ha)] at hlogT
      linarith
    have := mul_le_mul_of_nonneg_left h1 hT0.le
    linarith
  have hmainT : a * (1 - ε / 2) * T * Real.log T ≤ a * (T * (1 - 1 / 2 ^ K) * Real.log T) := by
    have h0 : 0 ≤ a * T * Real.log T := mul_nonneg (mul_nonneg ha.le hT0.le) hlog0
    have := mul_le_mul_of_nonneg_left (show 1 - ε / 2 ≤ 1 - 1 / 2 ^ K by linarith) h0
    linarith
  linarith

theorem aux_eq_zero_of_continuation (X : AuxiliaryLFunction) {ρ : ℂ} (him : ρ.im ≠ 0)
    (h : X.continuation ρ = 0) : riemannZeta ρ = 0 ∨ X.Λ ρ = 0 := by
  have h0 : ρ ≠ 0 := fun e => him (by rw [e, zero_im])
  have h1 : ρ ≠ 1 := ne_one_of_im_ne him
  have hc0 : ((1 / √2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr inv_sqrt_two_pos.ne'
  have hG : Gamma (((1 / √2 : ℝ) : ℂ) * ρ + 1) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => him ?_
    have hi := congrArg Complex.im hm
    rw [add_im, im_ofReal_mul, one_im, add_zero, neg_im, natCast_im, neg_zero] at hi
    rcases mul_eq_zero.mp hi with h2 | h2
    · exact absurd h2 inv_sqrt_two_pos.ne'
    · exact h2
  rw [AuxiliaryLFunction.continuation, mul_eq_zero, mul_eq_zero, mul_eq_zero] at h
  rcases h with ((hA | hΛ) | hL) | hB
  · left
    have hA' := (pow_eq_zero_iff (by norm_num : (128 : ℕ) ≠ 0)).mp hA
    have hξ : riemannXi ρ = 0 := by
      rcases mul_eq_zero.mp hA' with h2 | h2
      · exact absurd h2 (mul_ne_zero two_ne_zero hc0)
      · exact h2
    have h2 := two_mul_riemannXi h0 h1
    rw [hξ, mul_zero] at h2
    rcases mul_eq_zero.mp h2.symm with h3 | h3
    · exact absurd h3 (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    · rw [riemannZeta_def_of_ne_zero h0, h3, zero_div]
  · exact Or.inr hΛ
  · exact absurd hL (cpow_ofReal_ne_zero X.L_pos _)
  · exact absurd hB (pow_ne_zero _ (inv_ne_zero hG))

theorem aux_zeros_finite (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) (T : ℝ) :
    {ρ : ℂ | X.Λ ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := by
  have h1 : X.Λ 1 ≠ 0 := fun h => by
    have := (hz 1 h).1
    norm_num at this
  refine (Selberg.ZeroCount.finite_zeros_compact X.entire h1
    (isCompact_closedBall (0 : ℂ) (T + 1))).subset ?_
  rintro ρ ⟨h0, h2, h3⟩
  have hre := (hz ρ h0).1
  refine ⟨?_, h0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ T + 1 := by
      rw [hre, abs_of_pos h2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith

theorem aux_orderNat_split (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) {ρ : ℂ} (hre : 0 < ρ.re)
    (h1 : ρ ≠ 1) : analyticOrderNatAt X.continuation ρ =
      128 * analyticOrderNatAt riemannZeta ρ + (if X.Λ ρ = 0 then 1 else 0) := by
  have hord := aux_order_eq X hre h1
  have htop := analyticOrderAt_ne_top X.selbergClass_function X.hasFunctionalEquation ρ
  rw [hord] at htop
  have ht1 : 128 • analyticOrderAt riemannZeta ρ ≠ ⊤ := fun h => htop (by rw [h, top_add])
  have ht2 : analyticOrderAt X.Λ ρ ≠ ⊤ := fun h => htop (by rw [h, add_top])
  rw [← aux_orderNat_eq X hz ρ]
  simp only [analyticOrderNatAt]
  rw [hord, ENat.toNat_add ht1 ht2, nsmul_eq_mul, ENat.toNat_mul]
  simp

theorem aux_window (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) {t U T : ℝ} (ht : 0 < t)
    (hT : t + U ≤ T) :
    Selberg.zerosIn X.continuation t U - 128 * Selberg.zerosIn zetaMulSubOne t U ≤
      ((aux_zeros_finite X hz T).toFinset.filter fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + U).card := by
  set S : Finset ℂ := ((zetaZeros_finite T).toFinset ∪ (aux_zeros_finite X hz T).toFinset).filter
    fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + U with hS
  have hSmem : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ ≠ 1 := by
    intro ρ hρ
    rw [hS, mem_filter, mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρ, h1, -⟩ := hρ
    have him : 0 < ρ.im := by linarith
    refine ⟨?_, ne_one_of_im_ne him.ne'⟩
    rcases hρ with ⟨h0, -, -⟩ | ⟨h0, -, -⟩
    · exact (re_pos_of_riemannZeta_eq_zero h0 him.ne').1
    · rw [(hz ρ h0).1]
      norm_num
  have hg : Selberg.zerosIn X.continuation t U =
      ∑ ρ ∈ S, (analyticOrderNatAt X.continuation ρ : ℝ) := by
    have hA : {ρ : ℂ | X.continuation ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U} ⊆ ↑S := by
      rintro ρ ⟨h0, h1, h2⟩
      have him : 0 < ρ.im := by linarith
      rw [Finset.mem_coe, hS, mem_filter, mem_union, Set.Finite.mem_toFinset,
        Set.Finite.mem_toFinset]
      refine ⟨?_, h1, h2⟩
      rcases aux_eq_zero_of_continuation X him.ne' h0 with h3 | h3
      · exact Or.inl ⟨h3, him, by linarith⟩
      · exact Or.inr ⟨h3, him, by linarith⟩
    have hfin := S.finite_toSet.subset hA
    change ∑ᶠ ρ ∈ {ρ : ℂ | X.continuation ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U},
      (analyticOrderNatAt X.continuation ρ : ℝ) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_subset (fun ρ hρ => hA ((Set.Finite.mem_toFinset hfin).mp hρ))
      fun ρ hρS hρ => ?_
    rw [hS, mem_filter] at hρS
    obtain ⟨-, h1, h2⟩ := hρS
    have hne : X.continuation ρ ≠ 0 := fun h0 =>
      hρ ((Set.Finite.mem_toFinset hfin).mpr ⟨h0, h1, h2⟩)
    rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne), ENat.toNat_zero,
      Nat.cast_zero]
  have hζ : Selberg.zerosIn zetaMulSubOne t U =
      ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    have hA : {ρ : ℂ | zetaMulSubOne ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U} ⊆ ↑S := by
      rintro ρ ⟨h0, h1, h2⟩
      have him : 0 < ρ.im := by linarith
      rw [Finset.mem_coe, hS, mem_filter, mem_union, Set.Finite.mem_toFinset,
        Set.Finite.mem_toFinset]
      exact ⟨Or.inl ⟨(zetaMulSubOne_eq_zero_iff (ne_one_of_im_ne him.ne')).mp h0, him,
        by linarith⟩, h1, h2⟩
    have hfin := S.finite_toSet.subset hA
    change ∑ᶠ ρ ∈ {ρ : ℂ | zetaMulSubOne ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U},
      (analyticOrderNatAt zetaMulSubOne ρ : ℝ) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine (Finset.sum_subset (fun ρ hρ => hA ((Set.Finite.mem_toFinset hfin).mp hρ))
      fun ρ hρS hρ => ?_).trans (sum_congr rfl fun ρ hρ => ?_)
    · rw [hS, mem_filter] at hρS
      obtain ⟨-, h1, h2⟩ := hρS
      have hne : zetaMulSubOne ρ ≠ 0 := fun h0 =>
        hρ ((Set.Finite.mem_toFinset hfin).mpr ⟨h0, h1, h2⟩)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne), ENat.toNat_zero,
        Nat.cast_zero]
    · rw [analyticOrderNatAt_zetaMulSubOne (hSmem ρ hρ).2]
  have hpt : ∀ ρ ∈ S, (analyticOrderNatAt X.continuation ρ : ℝ) =
      128 * (analyticOrderNatAt riemannZeta ρ : ℝ) + (if X.Λ ρ = 0 then 1 else 0) := by
    intro ρ hρ
    obtain ⟨hre, h1⟩ := hSmem ρ hρ
    rw [aux_orderNat_split X hz hre h1]
    split_ifs <;> push_cast <;> ring
  have hsub : (S.filter fun ρ => X.Λ ρ = 0) ⊆
      (aux_zeros_finite X hz T).toFinset.filter fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + U := by
    intro ρ hρ
    rw [mem_filter] at hρ
    obtain ⟨hρS, h0⟩ := hρ
    rw [hS, mem_filter] at hρS
    obtain ⟨-, h1, h2⟩ := hρS
    rw [mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨h0, by linarith, by linarith⟩, h1, h2⟩
  have hc : ((S.filter fun ρ => X.Λ ρ = 0).card : ℝ) ≤
      (((aux_zeros_finite X hz T).toFinset.filter
        fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + U).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  rw [hg, hζ, sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_boole]
  linarith

theorem aux_windows (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) {T : ℝ} (hT : 0 < T) (K : ℕ) :
    ∑ k ∈ range K, (Selberg.zerosIn X.continuation (T / 2 ^ (k + 1)) (T / 2 ^ (k + 1) - 1) -
      128 * Selberg.zerosIn zetaMulSubOne (T / 2 ^ (k + 1)) (T / 2 ^ (k + 1) - 1)) ≤
      ((aux_zeros_finite X hz T).toFinset.card : ℝ) := by
  have hle : ∀ k : ℕ, T / 2 ^ (k + 1) ≤ T / 2 := fun k =>
    div_le_div_of_nonneg_left hT.le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have hdisj : (range K : Set ℕ).PairwiseDisjoint fun k =>
      (aux_zeros_finite X hz T).toFinset.filter fun ρ =>
        T / 2 ^ (k + 1) ≤ ρ.im ∧ ρ.im ≤ T / 2 ^ (k + 1) + (T / 2 ^ (k + 1) - 1) := by
    intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_filter]
    intro ρ _ hρ hρ'
    have key : ∀ k k' : ℕ, k < k' → T / 2 ^ (k + 1) ≤ ρ.im →
        ρ.im ≤ T / 2 ^ (k' + 1) + (T / 2 ^ (k' + 1) - 1) → False := by
      intro k k' hlt h1 h2
      have hp : T / 2 ^ (k' + 1) ≤ T / 2 ^ (k + 1 + 1) :=
        div_le_div_of_nonneg_left hT.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have he : T / 2 ^ (k + 1 + 1) + T / 2 ^ (k + 1 + 1) = T / 2 ^ (k + 1) := by
        rw [pow_succ]
        field_simp
        ring
      linarith
    rcases lt_or_gt_of_ne hkk' with hlt | hlt
    · exact key k k' hlt hρ.1 hρ'.2
    · exact key k' k hlt hρ'.1 hρ.2
  calc ∑ k ∈ range K, (Selberg.zerosIn X.continuation (T / 2 ^ (k + 1)) (T / 2 ^ (k + 1) - 1) -
        128 * Selberg.zerosIn zetaMulSubOne (T / 2 ^ (k + 1)) (T / 2 ^ (k + 1) - 1))
      ≤ ∑ k ∈ range K, ∑ ρ ∈ (aux_zeros_finite X hz T).toFinset.filter (fun ρ =>
          T / 2 ^ (k + 1) ≤ ρ.im ∧ ρ.im ≤ T / 2 ^ (k + 1) + (T / 2 ^ (k + 1) - 1)), (1 : ℝ) := by
        refine sum_le_sum fun k _ => ?_
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact aux_window X hz (div_pos hT (by positivity)) (by linarith [hle k])
    _ = ∑ ρ ∈ (range K).biUnion (fun k => (aux_zeros_finite X hz T).toFinset.filter
          fun ρ => T / 2 ^ (k + 1) ≤ ρ.im ∧ ρ.im ≤ T / 2 ^ (k + 1) + (T / 2 ^ (k + 1) - 1)),
          (1 : ℝ) := (sum_biUnion hdisj).symm
    _ ≤ ∑ ρ ∈ (aux_zeros_finite X hz T).toFinset, (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun k _ => filter_subset _ _)
          fun _ _ _ => zero_le_one
    _ = ((aux_zeros_finite X hz T).toFinset.card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]

theorem aux_window_ge (X : AuxiliaryLFunction) :
    ∃ C T₀ : ℝ, ∀ t U : ℝ, T₀ ≤ t → 1 ≤ U → U ≤ t →
      128 * (√2 - 1) / (2 * Real.pi) * U * Real.log t - C * (U + Real.log t) ≤
        Selberg.zerosIn X.continuation t U - 128 * Selberg.zerosIn zetaMulSubOne t U := by
  have hF := X.selbergClass_function
  obtain ⟨Cg, Tg, hg⟩ := ((hasFunctionalEquation_iff _ _ _ _).mp X.hasFunctionalEquation).rvm
    hF.1 ((hasEulerProduct_iff _).mp hF.2.2.1)
  obtain ⟨Cz, Tz, hzc⟩ :=
    zeta_continuation.rvm zeta_one ((hasEulerProduct_iff _).mp selbergClass_zeta.2.2.1)
  rw [zetaGammaFactor_degree] at hzc
  have hd : X.gammaFactor.toArchimedean.degree = 128 * √2 := by
    rw [GammaFactor.degree_toArchimedean, ← degree_eq hF X.hasFunctionalEquation]
    exact cor_degree hF rfl (fun _ => rfl) X.hasFunctionalEquation
  rw [hd] at hg
  refine ⟨Cg + 128 * Cz, max Tg Tz, fun t U ht hU hUt => ?_⟩
  have h1 := (abs_le.mp (hg t U (le_trans (le_max_left _ _) ht) hU hUt)).1
  have h2 := (abs_le.mp (hzc t U (le_trans (le_max_right _ _) ht) hU hUt)).2
  have e : 128 * (√2 - 1) / (2 * Real.pi) * U * Real.log t =
      128 * √2 / (2 * Real.pi) * U * Real.log t - 128 * (1 / (2 * Real.pi) * U * Real.log t) := by
    ring
  linarith

theorem cor_extra_zeros : ∃ (F : ArithmeticFunction ℂ) (G : GammaFactor) (g : ℂ → ℂ),
    SelbergClass F ∧ G.r = 128 ∧ (∀ j, G.lambda j = 1 / √2 ∧ G.mu j = 0) ∧ G.omega = 1 ∧
    HasFunctionalEquation F G 128 g ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ) ∧
    (∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ))) ∧
    ∀ c : ℝ, c < 128 * (√2 - 1) / (2 * Real.pi) → ∀ᶠ T in atTop,
      c * T * Real.log T ≤ ({ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        128 * analyticOrderNatAt riemannZeta ρ < analyticOrderNatAt g ρ}.ncard : ℝ) := by
  obtain ⟨X, hz, -⟩ := exists_aux_simple_zeros
  obtain ⟨C, T₀, hw⟩ := aux_window_ge X
  have hs : 1 < √2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have ha : 0 < 128 * (√2 - 1) / (2 * Real.pi) :=
    div_pos (by linarith) (by linarith [Real.pi_pos])
  refine ⟨X.function, X.gammaFactor, X.continuation, X.selbergClass_function, rfl,
    fun _ => ⟨rfl, rfl⟩, rfl, X.hasFunctionalEquation,
    fun _ _ h1 h2 => X.le_analyticOrderNatAt h1 h2, fun _ hs => X.continuation_eq_zero_iff hs,
    fun c hc => ?_⟩
  have hE : ∀ T : ℝ, {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      128 * analyticOrderNatAt riemannZeta ρ < analyticOrderNatAt X.continuation ρ} =
      {ρ : ℂ | X.Λ ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
    intro T
    ext ρ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, -, h3, h4, h5⟩
      refine ⟨?_, h3, h4⟩
      by_contra h0
      rw [aux_orderNat_split X hz h1 (ne_one_of_im_ne h3.ne'), ite_eq_right h0] at h5
      omega
    · rintro ⟨h0, h3, h4⟩
      have hre := (hz ρ h0).1
      have hre0 : 0 < ρ.re := by rw [hre]; norm_num
      refine ⟨hre0, by rw [hre]; norm_num, h3, h4, ?_⟩
      rw [aux_orderNat_split X hz hre0 (ne_one_of_im_ne h3.ne'), ite_eq_left h0]
      omega
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have h1 : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT)
    have h2 : c * T * Real.log T ≤ 0 := by nlinarith
    exact h2.trans (Nat.cast_nonneg _)
  · have hε : 0 < 1 - c / (128 * (√2 - 1) / (2 * Real.pi)) :=
      sub_pos.mpr ((div_lt_one ha).mpr hc)
    filter_upwards [eventually_ge_of_windows
      (N := fun T => ((aux_zeros_finite X hz T).toFinset.card : ℝ))
      (w := fun t U => Selberg.zerosIn X.continuation t U -
        128 * Selberg.zerosIn zetaMulSubOne t U) ha hε hw
      (fun T hT K => aux_windows X hz hT K)] with T hT
    have e : (1 - (1 - c / (128 * (√2 - 1) / (2 * Real.pi)))) *
        (128 * (√2 - 1) / (2 * Real.pi)) = c := by
      rw [show (1 : ℝ) - (1 - c / (128 * (√2 - 1) / (2 * Real.pi))) =
        c / (128 * (√2 - 1) / (2 * Real.pi)) by ring, div_mul_cancel₀ c ha.ne']
    rw [e] at hT
    rw [hE T, Set.ncard_eq_toFinset_card _ (aux_zeros_finite X hz T)]
    exact hT

theorem aux_window_eq (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) {t : ℝ} (ht : 0 < t) (U : ℝ) :
    Selberg.zerosIn X.continuation t U - 128 * Selberg.zerosIn zetaMulSubOne t U =
      ({ρ : ℂ | X.Λ ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U}.ncard : ℝ) := by
  set S : Finset ℂ := ((zetaZeros_finite (t + U)).toFinset ∪
    (aux_zeros_finite X hz (t + U)).toFinset).filter fun ρ => t ≤ ρ.im ∧ ρ.im ≤ t + U with hS
  have hSmem : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ ≠ 1 := by
    intro ρ hρ
    rw [hS, mem_filter, mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρ, h1, -⟩ := hρ
    have him : 0 < ρ.im := by linarith
    refine ⟨?_, ne_one_of_im_ne him.ne'⟩
    rcases hρ with ⟨h0, -, -⟩ | ⟨h0, -, -⟩
    · exact (re_pos_of_riemannZeta_eq_zero h0 him.ne').1
    · rw [(hz ρ h0).1]
      norm_num
  have hg : Selberg.zerosIn X.continuation t U =
      ∑ ρ ∈ S, (analyticOrderNatAt X.continuation ρ : ℝ) := by
    have hA : {ρ : ℂ | X.continuation ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U} ⊆ ↑S := by
      rintro ρ ⟨h0, h1, h2⟩
      have him : 0 < ρ.im := by linarith
      rw [Finset.mem_coe, hS, mem_filter, mem_union, Set.Finite.mem_toFinset,
        Set.Finite.mem_toFinset]
      refine ⟨?_, h1, h2⟩
      rcases aux_eq_zero_of_continuation X him.ne' h0 with h3 | h3
      · exact Or.inl ⟨h3, him, by linarith⟩
      · exact Or.inr ⟨h3, him, by linarith⟩
    have hfin := S.finite_toSet.subset hA
    change ∑ᶠ ρ ∈ {ρ : ℂ | X.continuation ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U},
      (analyticOrderNatAt X.continuation ρ : ℝ) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_subset (fun ρ hρ => hA ((Set.Finite.mem_toFinset hfin).mp hρ))
      fun ρ hρS hρ => ?_
    rw [hS, mem_filter] at hρS
    obtain ⟨-, h1, h2⟩ := hρS
    have hne : X.continuation ρ ≠ 0 := fun h0 =>
      hρ ((Set.Finite.mem_toFinset hfin).mpr ⟨h0, h1, h2⟩)
    rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne), ENat.toNat_zero,
      Nat.cast_zero]
  have hζ : Selberg.zerosIn zetaMulSubOne t U =
      ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    have hA : {ρ : ℂ | zetaMulSubOne ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U} ⊆ ↑S := by
      rintro ρ ⟨h0, h1, h2⟩
      have him : 0 < ρ.im := by linarith
      rw [Finset.mem_coe, hS, mem_filter, mem_union, Set.Finite.mem_toFinset,
        Set.Finite.mem_toFinset]
      exact ⟨Or.inl ⟨(zetaMulSubOne_eq_zero_iff (ne_one_of_im_ne him.ne')).mp h0, him,
        by linarith⟩, h1, h2⟩
    have hfin := S.finite_toSet.subset hA
    change ∑ᶠ ρ ∈ {ρ : ℂ | zetaMulSubOne ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U},
      (analyticOrderNatAt zetaMulSubOne ρ : ℝ) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine (Finset.sum_subset (fun ρ hρ => hA ((Set.Finite.mem_toFinset hfin).mp hρ))
      fun ρ hρS hρ => ?_).trans (sum_congr rfl fun ρ hρ => ?_)
    · rw [hS, mem_filter] at hρS
      obtain ⟨-, h1, h2⟩ := hρS
      have hne : zetaMulSubOne ρ ≠ 0 := fun h0 =>
        hρ ((Set.Finite.mem_toFinset hfin).mpr ⟨h0, h1, h2⟩)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne), ENat.toNat_zero,
        Nat.cast_zero]
    · rw [analyticOrderNatAt_zetaMulSubOne (hSmem ρ hρ).2]
  have hpt : ∀ ρ ∈ S, (analyticOrderNatAt X.continuation ρ : ℝ) =
      128 * (analyticOrderNatAt riemannZeta ρ : ℝ) + (if X.Λ ρ = 0 then 1 else 0) := by
    intro ρ hρ
    obtain ⟨hre, h1⟩ := hSmem ρ hρ
    rw [aux_orderNat_split X hz hre h1]
    split_ifs <;> push_cast <;> ring
  have hset : {ρ : ℂ | X.Λ ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U} =
      ↑(S.filter fun ρ => X.Λ ρ = 0) := by
    ext ρ
    rw [Finset.mem_coe, mem_filter, hS, mem_filter, mem_union, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨⟨Or.inr ⟨h0, by linarith, h2⟩, h1, h2⟩, h0⟩
    · rintro ⟨⟨-, h1, h2⟩, h0⟩
      exact ⟨h0, h1, h2⟩
  rw [hset, Set.ncard_coe_finset, hg, hζ, sum_congr rfl hpt, sum_add_distrib, ← mul_sum,
    sum_boole]
  ring

theorem zeta_window_card_le {t : ℝ} (ht : 0 < t) (U : ℝ) :
    ({ρ : ℂ | riemannZeta ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U}.ncard : ℝ) ≤
      Selberg.zerosIn zetaMulSubOne t U := by
  have hset : {ρ : ℂ | zetaMulSubOne ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U} =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U} := by
    ext ρ
    constructor
    · rintro ⟨h0, h1, h2⟩
      have him : ρ.im ≠ 0 := (by linarith : 0 < ρ.im).ne'
      exact ⟨(zetaMulSubOne_eq_zero_iff (ne_one_of_im_ne him)).mp h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      have him : ρ.im ≠ 0 := (by linarith : 0 < ρ.im).ne'
      exact ⟨(zetaMulSubOne_eq_zero_iff (ne_one_of_im_ne him)).mpr h0, h1, h2⟩
  have hfin : {ρ : ℂ | riemannZeta ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U}.Finite :=
    (zetaZeros_finite (t + U)).subset fun ρ ⟨h0, h1, h2⟩ => ⟨h0, by linarith, h2⟩
  change _ ≤ ∑ᶠ ρ ∈ {ρ : ℂ | zetaMulSubOne ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U},
    (analyticOrderNatAt zetaMulSubOne ρ : ℝ)
  rw [hset, finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin,
    card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun ρ hρ => ?_
  obtain ⟨h0, h1, -⟩ := (Set.Finite.mem_toFinset hfin).mp hρ
  have h1' : ρ ≠ 1 := ne_one_of_im_ne (by linarith : 0 < ρ.im).ne'
  rw [analyticOrderNatAt_zetaMulSubOne h1', Nat.cast_one]
  exact_mod_cast one_le_analyticOrderNatAt_riemannZeta h1' h0

theorem aux_window_le (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) :
    ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      ({ρ : ℂ | X.Λ ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + t}.ncard : ℝ) ≤
        128 * (√2 - 1) / (2 * Real.pi) * t * Real.log t + C * (t + Real.log t) := by
  have hF := X.selbergClass_function
  obtain ⟨Cg, Tg, hg⟩ := ((hasFunctionalEquation_iff _ _ _ _).mp X.hasFunctionalEquation).rvm
    hF.1 ((hasEulerProduct_iff _).mp hF.2.2.1)
  obtain ⟨Cz, Tz, hzc⟩ :=
    zeta_continuation.rvm zeta_one ((hasEulerProduct_iff _).mp selbergClass_zeta.2.2.1)
  rw [zetaGammaFactor_degree] at hzc
  have hd : X.gammaFactor.toArchimedean.degree = 128 * √2 := by
    rw [GammaFactor.degree_toArchimedean, ← degree_eq hF X.hasFunctionalEquation]
    exact cor_degree hF rfl (fun _ => rfl) X.hasFunctionalEquation
  rw [hd] at hg
  refine ⟨Cg + 128 * Cz, max (max Tg Tz) 1, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht2 : max Tg Tz ≤ t := le_trans (le_max_left _ _) ht
  have h1 := (abs_le.mp (hg t t (le_trans (le_max_left _ _) ht2) ht1 le_rfl)).2
  have h2 := (abs_le.mp (hzc t t (le_trans (le_max_right _ _) ht2) ht1 le_rfl)).1
  have h3 := aux_window_eq X hz (by linarith : (0 : ℝ) < t) t
  have e : 128 * (√2 - 1) / (2 * Real.pi) * t * Real.log t =
      128 * √2 / (2 * Real.pi) * t * Real.log t - 128 * (1 / (2 * Real.pi) * t * Real.log t) := by
    ring
  linarith

theorem zeta_window_le : ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
    ({ρ : ℂ | riemannZeta ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + t}.ncard : ℝ) ≤
      1 / (2 * Real.pi) * t * Real.log t + C * (t + Real.log t) := by
  obtain ⟨Cz, Tz, hzc⟩ :=
    zeta_continuation.rvm zeta_one ((hasEulerProduct_iff _).mp selbergClass_zeta.2.2.1)
  rw [zetaGammaFactor_degree] at hzc
  refine ⟨Cz, max Tz 1, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have h1 := (abs_le.mp (hzc t t (le_trans (le_max_left _ _) ht) ht1 le_rfl)).2
  have h2 := zeta_window_card_le (by linarith : (0 : ℝ) < t) t
  linarith

theorem ncard_le_windows (P : ℂ → Prop)
    (hfin : ∀ T : ℝ, {ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite) {T : ℝ} (hT : 0 < T) (K : ℕ) :
    ({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}.ncard : ℝ) ≤
      ({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T / 2 ^ K}.ncard : ℝ) +
      ∑ k ∈ range K, ({ρ : ℂ | P ρ ∧ T / 2 ^ (k + 1) ≤ ρ.im ∧
        ρ.im ≤ T / 2 ^ (k + 1) + T / 2 ^ (k + 1)}.ncard : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hpos : 0 < T / 2 ^ (K + 1) := div_pos hT (by positivity)
    have he : T / 2 ^ (K + 1) + T / 2 ^ (K + 1) = T / 2 ^ K := by
      rw [pow_succ]
      field_simp
      ring
    have hsub : {ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T / 2 ^ K} ⊆
        {ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T / 2 ^ (K + 1)} ∪
        {ρ : ℂ | P ρ ∧ T / 2 ^ (K + 1) ≤ ρ.im ∧ ρ.im ≤ T / 2 ^ (K + 1) + T / 2 ^ (K + 1)} := by
      rintro ρ ⟨h0, h1, h2⟩
      rcases le_or_gt ρ.im (T / 2 ^ (K + 1)) with h3 | h3
      · exact Or.inl ⟨h0, h1, h3⟩
      · exact Or.inr ⟨h0, h3.le, by rw [he]; exact h2⟩
    have hfin2 : {ρ : ℂ | P ρ ∧ T / 2 ^ (K + 1) ≤ ρ.im ∧
        ρ.im ≤ T / 2 ^ (K + 1) + T / 2 ^ (K + 1)}.Finite :=
      (hfin (T / 2 ^ (K + 1) + T / 2 ^ (K + 1))).subset fun ρ ⟨h0, h1, h2⟩ =>
        ⟨h0, by linarith, h2⟩
    have h1 := (Set.ncard_le_ncard hsub ((hfin _).union hfin2)).trans (Set.ncard_union_le _ _)
    have h2 : (({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T / 2 ^ K}.ncard : ℕ) : ℝ) ≤
        ({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T / 2 ^ (K + 1)}.ncard : ℝ) +
        ({ρ : ℂ | P ρ ∧ T / 2 ^ (K + 1) ≤ ρ.im ∧
          ρ.im ≤ T / 2 ^ (K + 1) + T / 2 ^ (K + 1)}.ncard : ℝ) := by
      exact_mod_cast h1
    linarith

theorem exists_dyadic {T₁ T : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T) :
    ∃ K : ℕ, T₁ ≤ T / 2 ^ K ∧ T / 2 ^ K ≤ 2 * T₁ := by
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near (show 1 ≤ T / T₁ by rw [le_div_iff₀ hT₁]; linarith)
    (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hT₁] at hK1
  rw [div_lt_iff₀ hT₁, pow_succ] at hK2
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  refine ⟨K, ?_, ?_⟩
  · rw [le_div_iff₀ h2]
    linarith
  · rw [div_le_iff₀ h2]
    linarith

theorem count_le_of_windows (P : ℂ → Prop)
    (hfin : ∀ T : ℝ, {ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite) {a C T₁ : ℝ} (ha : 0 ≤ a)
    (hT₁ : 1 ≤ T₁)
    (hw : ∀ t : ℝ, T₁ ≤ t → ({ρ : ℂ | P ρ ∧ t ≤ ρ.im ∧ ρ.im ≤ t + t}.ncard : ℝ) ≤
      a * t * Real.log t + C * (t + Real.log t)) :
    ∃ D : ℝ, ∀ T : ℝ, T₁ ≤ T →
      ({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}.ncard : ℝ) ≤ a * T * Real.log T + D * T := by
  refine ⟨({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T₁}.ncard : ℝ) + 2 * |C|, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨K, hs1, hs2⟩ := exists_dyadic (by linarith) hT
  have hcover := ncard_le_windows P hfin hT0 K
  have hsub : {ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T / 2 ^ K} ⊆
      {ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T₁} := fun ρ ⟨h0, h1, h2⟩ => ⟨h0, h1, h2.trans hs2⟩
  have hmono : (({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T / 2 ^ K}.ncard : ℕ) : ℝ) ≤
      ({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T₁}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub (hfin _)
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hb : ∀ k ∈ range K, ({ρ : ℂ | P ρ ∧ T / 2 ^ (k + 1) ≤ ρ.im ∧
      ρ.im ≤ T / 2 ^ (k + 1) + T / 2 ^ (k + 1)}.ncard : ℝ) ≤
      (a * Real.log T + 2 * |C|) * (T / 2 ^ (k + 1)) := by
    intro k hk
    have hk' : k + 1 ≤ K := by have := mem_range.mp hk; omega
    have htk : T₁ ≤ T / 2 ^ (k + 1) := hs1.trans
      (div_le_div_of_nonneg_left hT0.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk'))
    have hpos : 0 < T / 2 ^ (k + 1) := by linarith
    have hle : T / 2 ^ (k + 1) ≤ T := div_le_self hT0.le (one_le_pow₀ (by norm_num))
    have hl1 : Real.log (T / 2 ^ (k + 1)) ≤ Real.log T := Real.log_le_log hpos hle
    have hl0 : 0 ≤ Real.log (T / 2 ^ (k + 1)) := Real.log_nonneg (by linarith)
    have hl2 : Real.log (T / 2 ^ (k + 1)) ≤ T / 2 ^ (k + 1) :=
      (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    have hC1 : C * (T / 2 ^ (k + 1) + Real.log (T / 2 ^ (k + 1))) ≤
        |C| * (2 * (T / 2 ^ (k + 1))) :=
      calc C * (T / 2 ^ (k + 1) + Real.log (T / 2 ^ (k + 1)))
          ≤ |C| * (T / 2 ^ (k + 1) + Real.log (T / 2 ^ (k + 1))) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
        _ ≤ |C| * (2 * (T / 2 ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    have ha1 : a * (T / 2 ^ (k + 1)) * Real.log (T / 2 ^ (k + 1)) ≤
        a * (T / 2 ^ (k + 1)) * Real.log T :=
      mul_le_mul_of_nonneg_left hl1 (mul_nonneg ha hpos.le)
    have := hw _ htk
    linarith
  have hsumt : ∑ k ∈ range K, T / 2 ^ (k + 1) ≤ T := by
    rw [sum_geom_half]
    have : 0 ≤ 1 / (2 : ℝ) ^ K := by positivity
    nlinarith
  have h4 : ∑ k ∈ range K, ({ρ : ℂ | P ρ ∧ T / 2 ^ (k + 1) ≤ ρ.im ∧
      ρ.im ≤ T / 2 ^ (k + 1) + T / 2 ^ (k + 1)}.ncard : ℝ) ≤
      (a * Real.log T + 2 * |C|) * T := by
    refine (sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsumt (add_nonneg (mul_nonneg ha hlogT) (by positivity))
  have hM0 : (0 : ℝ) ≤ ({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T₁}.ncard : ℝ) := Nat.cast_nonneg _
  have hMT : ({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T₁}.ncard : ℝ) ≤
      ({ρ : ℂ | P ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 2 * T₁}.ncard : ℝ) * T :=
    le_mul_of_one_le_right hM0 (by linarith)
  linarith

theorem count_ge_of_windows {N : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {a C T₁ : ℝ} (ha : 0 ≤ a)
    (hT₁ : 2 ≤ T₁)
    (hw : ∀ t : ℝ, T₁ ≤ t → a * (t - 1) * Real.log t - C * ((t - 1) + Real.log t) ≤ w t (t - 1))
    (hN : ∀ T : ℝ, 0 < T → ∀ K : ℕ,
      ∑ k ∈ range K, w (T / 2 ^ (k + 1)) (T / 2 ^ (k + 1) - 1) ≤ N T) :
    ∃ D : ℝ, ∀ T : ℝ, T₁ ≤ T → a * T * Real.log T - D * T ≤ N T := by
  refine ⟨a * (2 * T₁ + 2 * Real.log 2) + a + 2 * |C|, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨K, hs1, hs2⟩ := exists_dyadic (by linarith) hT
  have hl2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hb : ∀ k ∈ range K, a * (T / 2 ^ (k + 1) * Real.log (T / 2 ^ (k + 1))) -
      (a + 2 * |C|) * (T / 2 ^ (k + 1)) ≤ w (T / 2 ^ (k + 1)) (T / 2 ^ (k + 1) - 1) := by
    intro k hk
    have hk' : k + 1 ≤ K := by have := mem_range.mp hk; omega
    have htk : T₁ ≤ T / 2 ^ (k + 1) := hs1.trans
      (div_le_div_of_nonneg_left hT0.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk'))
    have hpos : 0 < T / 2 ^ (k + 1) := by linarith
    have hl0 : 0 ≤ Real.log (T / 2 ^ (k + 1)) := Real.log_nonneg (by linarith)
    have hl3 : Real.log (T / 2 ^ (k + 1)) ≤ T / 2 ^ (k + 1) :=
      (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    have hC1 : C * ((T / 2 ^ (k + 1) - 1) + Real.log (T / 2 ^ (k + 1))) ≤
        |C| * (2 * (T / 2 ^ (k + 1))) :=
      calc C * ((T / 2 ^ (k + 1) - 1) + Real.log (T / 2 ^ (k + 1)))
          ≤ |C| * ((T / 2 ^ (k + 1) - 1) + Real.log (T / 2 ^ (k + 1))) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
        _ ≤ |C| * (2 * (T / 2 ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    have ha1 : a * Real.log (T / 2 ^ (k + 1)) ≤ a * (T / 2 ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hl3 ha
    have h5 := hw _ htk
    have e : a * (T / 2 ^ (k + 1) - 1) * Real.log (T / 2 ^ (k + 1)) =
        a * (T / 2 ^ (k + 1) * Real.log (T / 2 ^ (k + 1))) - a * Real.log (T / 2 ^ (k + 1)) := by
      ring
    linarith
  have hsum : a * ∑ k ∈ range K, T / 2 ^ (k + 1) * Real.log (T / 2 ^ (k + 1)) -
      (a + 2 * |C|) * ∑ k ∈ range K, T / 2 ^ (k + 1) ≤ N T := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (sum_le_sum hb).trans (hN T hT0 K)
  have hlogt : ∀ k ∈ range K, Real.log (T / 2 ^ (k + 1)) = Real.log T - (k + 1) * Real.log 2 := by
    intro k _
    rw [Real.log_div hT0.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have e1 : ∑ k ∈ range K, T / 2 ^ (k + 1) * Real.log (T / 2 ^ (k + 1)) =
      T * (1 - 1 / 2 ^ K) * Real.log T -
        Real.log 2 * ∑ k ∈ range K, T / 2 ^ (k + 1) * (k + 1) := by
    have h1 : ∀ k ∈ range K, T / 2 ^ (k + 1) * Real.log (T / 2 ^ (k + 1)) =
        T / 2 ^ (k + 1) * Real.log T - Real.log 2 * (T / 2 ^ (k + 1) * (k + 1)) := fun k hk => by
      rw [hlogt k hk]
      ring
    rw [sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_geom_half T K]
  have e2 := sum_mul_geom_half_le T hT0.le K
  rw [e1, sum_geom_half T K] at hsum
  have hsK : T * (1 - 1 / 2 ^ K) = T - T / 2 ^ K := by ring
  rw [hsK] at hsum
  have hlogTle : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have h1 : T / 2 ^ K * Real.log T ≤ 2 * T₁ * T :=
    (mul_le_mul_of_nonneg_right hs2 hlogT).trans
      (mul_le_mul_of_nonneg_left hlogTle (by linarith))
  have h2 : Real.log 2 * ∑ k ∈ range K, T / 2 ^ (k + 1) * (k + 1) ≤ Real.log 2 * (2 * T) :=
    mul_le_mul_of_nonneg_left e2 hl2
  have h1a := mul_le_mul_of_nonneg_left h1 ha
  have h2a := mul_le_mul_of_nonneg_left h2 ha
  have hs0 : 0 ≤ T / 2 ^ K := by positivity
  have h3 : 0 ≤ (a + 2 * |C|) * (T / 2 ^ K) := mul_nonneg (add_nonneg ha (by positivity)) hs0
  linarith

theorem aux_extra_set (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) (T : ℝ) :
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      128 * analyticOrderNatAt riemannZeta ρ < analyticOrderNatAt X.continuation ρ} =
      {ρ : ℂ | X.Λ ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  ext ρ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, -, h3, h4, h5⟩
    refine ⟨?_, h3, h4⟩
    by_contra h0
    rw [aux_orderNat_split X hz h1 (ne_one_of_im_ne h3.ne'), ite_eq_right h0] at h5
    omega
  · rintro ⟨h0, h3, h4⟩
    have hre := (hz ρ h0).1
    have hre0 : 0 < ρ.re := by rw [hre]; norm_num
    refine ⟨hre0, by rw [hre]; norm_num, h3, h4, ?_⟩
    rw [aux_orderNat_split X hz hre0 (ne_one_of_im_ne h3.ne'), ite_eq_left h0]
    omega

theorem aux_count (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) :
    ∃ D T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |({ρ : ℂ | X.Λ ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.ncard : ℝ) -
        128 * (√2 - 1) / (2 * Real.pi) * T * Real.log T| ≤ D * T := by
  have hs : 1 < √2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have ha : 0 < 128 * (√2 - 1) / (2 * Real.pi) :=
    div_pos (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨C₁, T₁, hw₁⟩ := aux_window_le X hz
  obtain ⟨D₁, hD₁⟩ := count_le_of_windows (fun ρ => X.Λ ρ = 0) (aux_zeros_finite X hz) ha.le
    (le_max_right T₁ 1) fun t ht => hw₁ t (le_trans (le_max_left _ _) ht)
  obtain ⟨C₂, T₂, hw₂⟩ := aux_window_ge X
  obtain ⟨D₂, hD₂⟩ := count_ge_of_windows
    (N := fun T => ((aux_zeros_finite X hz T).toFinset.card : ℝ))
    (w := fun t U => Selberg.zerosIn X.continuation t U -
      128 * Selberg.zerosIn zetaMulSubOne t U)
    ha.le (le_max_right T₂ 2)
    (fun t ht => hw₂ t (t - 1) (le_trans (le_max_left _ _) ht)
      (by linarith [le_max_right T₂ 2]) (by linarith))
    (fun T hT K => aux_windows X hz hT K)
  refine ⟨max D₁ D₂, max (max T₁ 1) (max T₂ 2), fun T hT => ?_⟩
  have hA := hD₁ T (le_trans (le_max_left _ _) hT)
  have hB := hD₂ T (le_trans (le_max_right _ _) hT)
  beta_reduce at hA hB
  rw [← Set.ncard_eq_toFinset_card _ (aux_zeros_finite X hz T)] at hB
  have hT0 : 0 ≤ T := by linarith [le_max_right T₂ 2, le_max_right (max T₁ 1) (max T₂ 2)]
  have h1 : D₁ * T ≤ max D₁ D₂ * T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT0
  have h2 : D₂ * T ≤ max D₁ D₂ * T := mul_le_mul_of_nonneg_right (le_max_right _ _) hT0
  rw [abs_le]
  constructor <;> linarith

theorem zeta_count_le : ∃ D T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.ncard : ℝ) ≤
      1 / (2 * Real.pi) * T * Real.log T + D * T := by
  obtain ⟨C, T₁, hw⟩ := zeta_window_le
  obtain ⟨D, hD⟩ := count_le_of_windows (fun ρ => riemannZeta ρ = 0) zetaZeros_finite
    (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)) (le_max_right T₁ 1)
    fun t ht => hw t (le_trans (le_max_left _ _) ht)
  exact ⟨D, max T₁ 1, hD⟩

theorem aux_simple_count (X : AuxiliaryLFunction)
    (hz : ∀ s, X.Λ s = 0 → s.re = 1 / 2 ∧ deriv X.Λ s ≠ 0) (c : ℝ)
    (hc : c < (128 * (√2 - 1) - 1) / (2 * Real.pi)) :
    ∀ᶠ T in atTop, c * T * Real.log T ≤ ({ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      riemannZeta ρ ≠ 0 ∧ analyticOrderNatAt X.continuation ρ = 1}.ncard : ℝ) := by
  obtain ⟨D₁, T₁, h1⟩ := aux_count X hz
  obtain ⟨D₂, T₂, h2⟩ := zeta_count_le
  set δ : ℝ := (128 * (√2 - 1) - 1) / (2 * Real.pi) - c with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  filter_upwards [eventually_ge_atTop (max (max T₁ T₂) (max 1 (Real.exp ((D₁ + D₂) / δ))))]
    with T hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : Real.exp ((D₁ + D₂) / δ) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hlog : (D₁ + D₂) / δ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT4
  have hlog' : D₁ + D₂ ≤ Real.log T * δ := (div_le_iff₀ hδ0).mp hlog
  have hprod : (D₁ + D₂) * T ≤ Real.log T * δ * T := mul_le_mul_of_nonneg_right hlog' hT0.le
  have hA := (abs_le.mp (h1 T hT1)).1
  have hB := h2 T hT2
  have hsubS : {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      riemannZeta ρ ≠ 0 ∧ analyticOrderNatAt X.continuation ρ = 1} ⊆
      {ρ : ℂ | X.Λ ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
    rintro ρ ⟨h3, -, h5, h6, -, h8⟩
    have e1 := aux_orderNat_split X hz h3 (ne_one_of_im_ne h5.ne')
    refine ⟨?_, h5, h6⟩
    by_contra h0
    rw [ite_eq_right h0] at e1
    omega
  have hsub : {ρ : ℂ | X.Λ ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} ⊆
      {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        riemannZeta ρ ≠ 0 ∧ analyticOrderNatAt X.continuation ρ = 1} ∪
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
    rintro ρ ⟨h0, h3, h4⟩
    by_cases hζ : riemannZeta ρ = 0
    · exact Or.inr ⟨hζ, h3, h4⟩
    · have hre := (hz ρ h0).1
      have hre0 : 0 < ρ.re := by rw [hre]; norm_num
      have hre1 : ρ.re < 1 := by rw [hre]; norm_num
      have e1 := aux_orderNat_split X hz hre0 (ne_one_of_im_ne h3.ne')
      have e2 := (cor_order_zeta_eq_zero (ne_one_of_im_ne h3.ne')).mpr hζ
      rw [ite_eq_left h0] at e1
      have e3 : analyticOrderNatAt X.continuation ρ = 1 := by omega
      exact Or.inl ⟨hre0, hre1, h3, h4, hζ, e3⟩
  have hfinZ : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := zetaZeros_finite T
  have hle := (Set.ncard_le_ncard hsub
    (((aux_zeros_finite X hz T).subset hsubS).union hfinZ)).trans (Set.ncard_union_le _ _)
  have hle' : ({ρ : ℂ | X.Λ ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.ncard : ℝ) ≤
      ({ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        riemannZeta ρ ≠ 0 ∧ analyticOrderNatAt X.continuation ρ = 1}.ncard : ℝ) +
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.ncard : ℝ) := by
    exact_mod_cast hle
  have e : c * T * Real.log T = (128 * (√2 - 1) / (2 * Real.pi) - 1 / (2 * Real.pi)) * T *
      Real.log T - δ * T * Real.log T := by
    rw [hδ]
    ring
  linarith

theorem cor_extra_zeros_count :
    ∃ (F : ArithmeticFunction ℂ) (G : GammaFactor) (g : ℂ → ℂ) (Λ : ℂ → ℂ),
    SelbergClass F ∧ G.r = 128 ∧ (∀ j, G.lambda j = 1 / √2 ∧ G.mu j = 0) ∧ G.omega = 1 ∧
    HasFunctionalEquation F G 128 g ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ) ∧
    (∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ))) ∧
    Differentiable ℂ Λ ∧ (∀ s, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0) ∧
    (∀ t U : ℝ, 0 < t → Selberg.zerosIn g t U - 128 * Selberg.zerosIn zetaMulSubOne t U =
      ({ρ : ℂ | Λ ρ = 0 ∧ t ≤ ρ.im ∧ ρ.im ≤ t + U}.ncard : ℝ)) ∧
    (∃ D T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |({ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        128 * analyticOrderNatAt riemannZeta ρ < analyticOrderNatAt g ρ}.ncard : ℝ) -
        128 * (√2 - 1) / (2 * Real.pi) * T * Real.log T| ≤ D * T) ∧
    ∀ c : ℝ, c < (128 * (√2 - 1) - 1) / (2 * Real.pi) → ∀ᶠ T in atTop,
      c * T * Real.log T ≤ ({ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        riemannZeta ρ ≠ 0 ∧ analyticOrderNatAt g ρ = 1}.ncard : ℝ) := by
  obtain ⟨X, hz, -⟩ := exists_aux_simple_zeros
  obtain ⟨D, T₀, hD⟩ := aux_count X hz
  refine ⟨X.function, X.gammaFactor, X.continuation, X.Λ, X.selbergClass_function, rfl,
    fun _ => ⟨rfl, rfl⟩, rfl, X.hasFunctionalEquation,
    fun _ _ h1 h2 => X.le_analyticOrderNatAt h1 h2, fun _ hs => X.continuation_eq_zero_iff hs,
    X.entire, hz, fun t U ht => aux_window_eq X hz ht U, ⟨D, T₀, fun T hT => ?_⟩,
    fun c hc => aux_simple_count X hz c hc⟩
  rw [aux_extra_set X hz T]
  exact hD T hT

end P0022
