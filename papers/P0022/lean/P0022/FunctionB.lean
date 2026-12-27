module

public import P0022.FunctionA

public section

namespace P0022

open B0072 Filter Finset
open scoped ArithmeticFunction.zeta

theorem sum_order_le {F : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hF : SelbergClass F) (hr : G.r = 128) (hl : ∀ j, G.lambda j = 1 / √2)
    (hFE : HasFunctionalEquation F G m g)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ)
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    {r : ℕ} {P : Fin r → ArithmeticFunction ℂ} (hP : ∀ i, IsPrimitive (P i))
    (hprod : ∏ i, P i = F) {GP : Fin r → GammaFactor} {mP : Fin r → ℕ}
    {gP : Fin r → ℂ → ℂ} (hFEP : ∀ i, HasFunctionalEquation (P i) (GP i) (mP i) (gP i))
    (T : ℝ) :
    ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ∑ i, ∑ ρ ∈ (zetaZeros_finite T).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
        (analyticOrderNatAt (gP i) ρ : ℝ) := by
  have hPS : ∀ i, SelbergClass (P i) := fun i => (hP i).1
  have hrle := cor_factor_count hF hr hl hFE htriv hP hprod
  have hfs : ∀ z : ℂ, 1 < z.re →
      LSeriesHasSum (fun n => (∏ i, P i) n) z (g z / (z - 1) ^ m) := by
    rw [hprod]
    exact hFE.2.2.1
  have hρ : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
      analyticOrderNatAt riemannZeta ρ ≤
        ∑ i ∈ univ with 2 ≤ analyticOrderNatAt (gP i) ρ, analyticOrderNatAt (gP i) ρ := by
    intro ρ h0 h1 h2 h3
    have hρ1 : ρ ≠ 1 := ne_one_of_im_ne h3.ne'
    have hsum : analyticOrderNatAt g ρ = ∑ i, analyticOrderNatAt (gP i) ρ := by
      have h₁ := analyticOrderAt_eq_sum univ (fun i _ => hFEP i) hFE.1 hfs hρ1
      have h₂ : ∀ i, analyticOrderAt (gP i) ρ = (analyticOrderNatAt (gP i) ρ : ℕ∞) :=
        fun i => (ENat.natCast_toNat (analyticOrderAt_ne_top (hPS i) (hFEP i) ρ)).symm
      simp only [h₂] at h₁
      rw [analyticOrderNatAt, h₁, ← Nat.cast_sum, ENat.toNat_natCast]
    have hm := one_le_analyticOrderNatAt_riemannZeta hρ1 h0
    have h128 := hord ρ h0 h1 h2
    have hsplit := sum_filter_add_sum_filter_not univ (fun i => 2 ≤ analyticOrderNatAt (gP i) ρ)
      fun i => analyticOrderNatAt (gP i) ρ
    have hsmall : ∑ i ∈ univ with ¬2 ≤ analyticOrderNatAt (gP i) ρ,
        analyticOrderNatAt (gP i) ρ ≤ r := by
      calc _ ≤ ∑ i ∈ univ with ¬2 ≤ analyticOrderNatAt (gP i) ρ, 1 :=
            sum_le_sum fun i hi => by
              have := (mem_filter.mp hi).2
              omega
        _ ≤ ∑ _i : Fin r, 1 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => zero_le_one
        _ = r := by simp
    omega
  calc _ ≤ ∑ ρ ∈ (zetaZeros_finite T).toFinset,
        ∑ i ∈ univ with 2 ≤ analyticOrderNatAt (gP i) ρ, (analyticOrderNatAt (gP i) ρ : ℝ) :=
        sum_le_sum fun ρ hρT => by
          obtain ⟨h0, h3, -⟩ := (Set.Finite.mem_toFinset _).mp hρT
          obtain ⟨h1, h2⟩ := re_pos_of_riemannZeta_eq_zero h0 h3.ne'
          exact_mod_cast hρ ρ h0 h1 h2 h3
    _ = _ := by
        simp only [sum_filter]
        exact sum_comm

theorem sum_large_order_ge {F : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hF : SelbergClass F) (hr : G.r = 128) (hl : ∀ j, G.lambda j = 1 / √2)
    (hFE : HasFunctionalEquation F G m g)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ)
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    {r : ℕ} {P : Fin r → ArithmeticFunction ℂ} (hP : ∀ i, IsPrimitive (P i))
    (hprod : ∏ i, P i = F) {GP : Fin r → GammaFactor} {mP : Fin r → ℕ}
    {gP : Fin r → ℂ → ℂ} (hFEP : ∀ i, HasFunctionalEquation (P i) (GP i) (mP i) (gP i))
    {ρ : ℂ} (h0 : riemannZeta ρ = 0) (h1 : 0 < ρ.re) (h2 : ρ.re < 1) :
    (128 * analyticOrderNatAt riemannZeta ρ : ℤ) - (r - 1) ≤
      ∑ i ∈ univ with 2 ≤ analyticOrderNatAt (gP i) ρ, (analyticOrderNatAt (gP i) ρ : ℤ) ∧
    39 * analyticOrderNatAt riemannZeta ρ ≤
      ∑ i ∈ univ with 2 ≤ analyticOrderNatAt (gP i) ρ, analyticOrderNatAt (gP i) ρ := by
  have hPS : ∀ i, SelbergClass (P i) := fun i => (hP i).1
  have hrle := cor_factor_count hF hr hl hFE htriv hP hprod
  have hfs : ∀ z : ℂ, 1 < z.re →
      LSeriesHasSum (fun n => (∏ i, P i) n) z (g z / (z - 1) ^ m) := by
    rw [hprod]
    exact hFE.2.2.1
  have hρ1 : ρ ≠ 1 := ne_one_of_re_ne h2.ne
  have hsum : analyticOrderNatAt g ρ = ∑ i, analyticOrderNatAt (gP i) ρ := by
    have h₁ := analyticOrderAt_eq_sum univ (fun i _ => hFEP i) hFE.1 hfs hρ1
    have h₂ : ∀ i, analyticOrderAt (gP i) ρ = (analyticOrderNatAt (gP i) ρ : ℕ∞) :=
      fun i => (ENat.natCast_toNat (analyticOrderAt_ne_top (hPS i) (hFEP i) ρ)).symm
    simp only [h₂] at h₁
    rw [analyticOrderNatAt, h₁, ← Nat.cast_sum, ENat.toNat_natCast]
  have hm := one_le_analyticOrderNatAt_riemannZeta hρ1 h0
  have h128 := hord ρ h0 h1 h2
  have hsplit := sum_filter_add_sum_filter_not univ (fun i => 2 ≤ analyticOrderNatAt (gP i) ρ)
    fun i => analyticOrderNatAt (gP i) ρ
  have hsmall : ∑ i ∈ univ with ¬2 ≤ analyticOrderNatAt (gP i) ρ,
      analyticOrderNatAt (gP i) ρ ≤ #{i ∈ univ | ¬2 ≤ analyticOrderNatAt (gP i) ρ} := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun i hi => by
      have := (mem_filter.mp hi).2
      omega
  have hcard := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin r))) (fun i => 2 ≤ analyticOrderNatAt (gP i) ρ)
  rw [card_univ, Fintype.card_fin] at hcard
  have hbig : 1 ≤ #{i ∈ univ | 2 ≤ analyticOrderNatAt (gP i) ρ} := by
    by_contra hc
    have hc0 : #{i ∈ univ | 2 ≤ analyticOrderNatAt (gP i) ρ} = 0 := by omega
    rw [card_eq_zero] at hc0
    rw [hc0, sum_empty] at hsplit
    omega
  have hnat : 128 * analyticOrderNatAt riemannZeta ρ ≤
      ∑ i ∈ univ with 2 ≤ analyticOrderNatAt (gP i) ρ, analyticOrderNatAt (gP i) ρ + (r - 1) := by
    omega
  refine ⟨?_, by omega⟩
  rw [← Nat.cast_sum]
  omega

theorem sum_order_mul_le {F : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hF : SelbergClass F) (hr : G.r = 128) (hl : ∀ j, G.lambda j = 1 / √2)
    (hFE : HasFunctionalEquation F G m g)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ)
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    {r : ℕ} {P : Fin r → ArithmeticFunction ℂ} (hP : ∀ i, IsPrimitive (P i))
    (hprod : ∏ i, P i = F) {GP : Fin r → GammaFactor} {mP : Fin r → ℕ}
    {gP : Fin r → ℂ → ℂ} (hFEP : ∀ i, HasFunctionalEquation (P i) (GP i) (mP i) (gP i))
    (T : ℝ) :
    39 * ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ∑ i, ∑ ρ ∈ (zetaZeros_finite T).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
        (analyticOrderNatAt (gP i) ρ : ℝ) := by
  rw [mul_sum]
  calc _ ≤ ∑ ρ ∈ (zetaZeros_finite T).toFinset,
        ∑ i ∈ univ with 2 ≤ analyticOrderNatAt (gP i) ρ, (analyticOrderNatAt (gP i) ρ : ℝ) :=
        sum_le_sum fun ρ hρT => by
          obtain ⟨h0, h3, -⟩ := (Set.Finite.mem_toFinset _).mp hρT
          obtain ⟨h1, h2⟩ := re_pos_of_riemannZeta_eq_zero h0 h3.ne'
          exact_mod_cast (sum_large_order_ge hF hr hl hFE hord htriv hP hprod hFEP h0 h1 h2).2
    _ = _ := by
        simp only [sum_filter]
        exact sum_comm

theorem cor_all_factors : ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ (F : ArithmeticFunction ℂ) (G : GammaFactor) (m : ℕ) (g : ℂ → ℂ), SelbergClass F →
      G.r = 128 → (∀ j, G.lambda j = 1 / √2) → HasFunctionalEquation F G m g →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ) →
      (∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ))) →
      ∀ (r : ℕ) (P : Fin r → ArithmeticFunction ℂ) (GP : Fin r → GammaFactor)
        (mP : Fin r → ℕ) (gP : Fin r → ℂ → ℂ), (∀ i, IsPrimitive (P i)) → ∏ i, P i = F →
        (∀ i, HasFunctionalEquation (P i) (GP i) (mP i) (gP i)) → ∀ T : ℝ, T₀ ≤ T →
        T * Real.log T / (8 * Real.pi) ≤
          ∑ i, ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
            2 ≤ analyticOrderNatAt (gP i) ρ), (analyticOrderNatAt (gP i) ρ : ℝ) := by
  obtain ⟨T₀, hT₀, hT⟩ := eventually_sum_order_ge
  refine ⟨T₀, hT₀, fun _ _ _ _ hF hr hl hFE hord htriv _ _ _ _ _ hP hprod hFEP T hT' => ?_⟩
  simp only [finsum_order_eq]
  exact (hT T hT').trans (sum_order_le hF hr hl hFE hord htriv hP hprod hFEP T)

theorem cor_B : ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    2 < Selberg.degree P ∧ Irrational (Selberg.degree P) ∧
    (∀ (G' : GammaFactor) (m' : ℕ) (g' : ℂ → ℂ), HasFunctionalEquation P G' m' g' →
      ∀ s : ℂ, s.re < 0 → g' s = 0 → ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)) ∧
    (∀ (G' : GammaFactor) (m' : ℕ) (g' : ℂ → ℂ), HasFunctionalEquation P G' m' g' →
      ∀ j, ∃ k a : ℕ, 0 < k ∧ G'.lambda j = 1 / (k * √2) ∧ G'.mu j = a / k) ∧
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ 2 ≤ analyticOrderNatAt g ρ}.Infinite ∧
    {n : ℕ | 1 / (720 * Real.pi) * n * Real.log n ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ n ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ)}.Infinite := by
  obtain ⟨F, G, _g, hF, hr, hl, -, hFE, hord, htriv⟩ := thm_A
  have hl' : ∀ j, G.lambda j = 1 / √2 := fun j => (hl j).1
  obtain ⟨r, P, hP, hprod⟩ := Selberg.Member.factors hF.member
  have hPP : ∀ i, IsPrimitive (P i) := fun i =>
    (isPrimitive_iff _).mpr ((Selberg.primitive_iff_selbergClass _).mp (hP i))
  have hPS : ∀ i, SelbergClass (P i) := fun i => (hPP i).1
  choose _GP mP gP hFEP using fun i => (hPS i).2.2.2
  have hrle := cor_factor_count hF hr hl' hFE htriv hPP hprod
  have hN := sum_order_le hF hr hl' hFE hord htriv hPP hprod hFEP
  obtain ⟨T₀, -, hT⟩ := eventually_sum_order_ge
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have h1 := (hT (max T₀ 3) (le_max_left _ _)).trans (hN (max T₀ 3))
    simp only [univ_eq_empty, sum_empty] at h1
    have h3 : (3 : ℝ) ≤ max T₀ 3 := le_max_right _ _
    have hlog : 0 < Real.log (max T₀ 3) := Real.log_pos (by linarith)
    have : 0 < max T₀ 3 * Real.log (max T₀ 3) / (8 * Real.pi) := by positivity
    linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hne : Nonempty (Fin r) := ⟨⟨0, hrpos⟩⟩
  have hchoice : ∀ n : ℕ, ∃ i : Fin r, T₀ ≤ n →
      (n : ℝ) * Real.log n / (8 * Real.pi) / r ≤
        ∑ ρ ∈ (zetaZeros_finite n).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
          (analyticOrderNatAt (gP i) ρ : ℝ) := by
    intro n
    by_cases hn : T₀ ≤ (n : ℝ)
    · by_contra hcon
      push Not at hcon
      have hlt := sum_lt_sum_of_nonempty univ_nonempty fun i _ => (hcon i).2
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hrR.ne'] at hlt
      linarith [(hT n hn).trans (hN n)]
    · exact ⟨⟨0, hrpos⟩, fun h => absurd h hn⟩
  choose f hf using hchoice
  obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hset : (f ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hinf
  have hA : {n : ℕ | 1 / (720 * Real.pi) * n * Real.log n ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ n ∧
        2 ≤ analyticOrderNatAt (gP i₀) ρ), (analyticOrderNatAt (gP i₀) ρ : ℝ)}.Infinite := by
    refine (hset.sdiff (Set.finite_Iio ⌈T₀⌉₊)).mono ?_
    rintro n ⟨hn, hnT⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
    simp only [Set.mem_Iio, not_lt] at hnT
    have hfn := hf n (Nat.ceil_le.mp hnT)
    rw [hn] at hfn
    have hx : 0 ≤ (n : ℝ) * Real.log n :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n)
    have hr90 : (r : ℝ) ≤ 90 := by exact_mod_cast hrle
    have hb : 8 * Real.pi * r ≤ 720 * Real.pi := by nlinarith [Real.pi_pos]
    show 1 / (720 * Real.pi) * n * Real.log n ≤ _
    rw [finsum_order_eq]
    refine le_trans ?_ hfn
    rw [div_div, show 1 / (720 * Real.pi) * (n : ℝ) * Real.log n =
      n * Real.log n / (720 * Real.pi) by ring,
      div_le_div_iff₀ (by positivity) (mul_pos (by positivity) hrR)]
    nlinarith [mul_le_mul_of_nonneg_left hb hx]
  have hZ : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧
      2 ≤ analyticOrderNatAt (gP i₀) ρ}.Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ : ∃ M : ℝ,
        ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt (gP i₀) ρ : ℝ) ≤ M := ⟨_, le_rfl⟩
    obtain ⟨n, hn, hlt⟩ := hA.exists_gt (⌈720 * Real.pi * M⌉₊ + 1)
    simp only [Set.mem_ofPred_eq] at hn
    have hle : ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ n ∧
        2 ≤ analyticOrderNatAt (gP i₀) ρ), (analyticOrderNatAt (gP i₀) ρ : ℝ) ≤ M := by
      rw [finsum_order_eq]
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _) hM
      intro ρ hρ
      obtain ⟨hρT, h2⟩ := mem_filter.mp hρ
      obtain ⟨h0, h3, -⟩ := (Set.Finite.mem_toFinset _).mp hρT
      exact (Set.Finite.mem_toFinset _).mpr ⟨h0, h3, h2⟩
    have hnpos : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hnl : (n : ℝ) - 1 ≤ n * Real.log n := by
      have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hnpos) hnpos.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hnpos.ne'] at h1
      exact h1
    have hceil := Nat.le_ceil (720 * Real.pi * M)
    have hltR : (⌈720 * Real.pi * M⌉₊ : ℝ) + 1 < n := by exact_mod_cast hlt
    have h4 := hn.trans hle
    rw [show 1 / (720 * Real.pi) * (n : ℝ) * Real.log n =
      n * Real.log n / (720 * Real.pi) by ring, div_le_iff₀ (by positivity)] at h4
    nlinarith [Real.pi_pos]
  have hc : SelbergClass (∏ l ∈ univ.erase i₀, P l) :=
    (selbergClass_iff _).mpr
      (Selberg.SelbergClass.prod _ fun l => (selbergClass_iff _).mp (hPS l))
  have hFi : F = P i₀ * ∏ l ∈ univ.erase i₀, P l := by
    rw [mul_prod_erase univ P (mem_univ i₀), hprod]
  obtain ⟨hd, hirr, hzz, -⟩ := cor_factor_shape hFE htriv (hPS i₀) hc hFi (hPP i₀).2.1
  refine ⟨P i₀, mP i₀, gP i₀, hPP i₀, fun hζ => ?_, (hFEP i₀).1, (hFEP i₀).2.2.1, hd, hirr,
    hzz, fun _ _ _ hFE' j => cor_factor_gamma hFE htriv (hPS i₀) hc hFi (hPP i₀).2.1 hFE' j,
    hZ, hA⟩
  rw [hζ, degree_zeta] at hd
  norm_num at hd

theorem cor_B_frequently : ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    ∃ᶠ T in atTop, 1 / (720 * Real.pi) * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ) := by
  obtain ⟨P, m, g, h1, h2, h3, h4, -, -, -, -, -, hA⟩ := cor_B
  refine ⟨P, m, g, h1, h2, h3, h4, ?_⟩
  rw [frequently_atTop]
  intro a
  obtain ⟨n, hn, han⟩ := hA.exists_gt ⌈a⌉₊
  exact ⟨n, (Nat.le_ceil a).trans (by exact_mod_cast han.le), hn⟩

theorem cor_B_constant : ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    ∃ᶠ T in atTop, 13 / (240 * Real.pi) * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ) := by
  obtain ⟨F, G, _g, hF, hr, hl, -, hFE, hord, htriv⟩ := thm_A
  have hl' : ∀ j, G.lambda j = 1 / √2 := fun j => (hl j).1
  obtain ⟨r, P, hP, hprod⟩ := Selberg.Member.factors hF.member
  have hPP : ∀ i, IsPrimitive (P i) := fun i =>
    (isPrimitive_iff _).mpr ((Selberg.primitive_iff_selbergClass _).mp (hP i))
  have hPS : ∀ i, SelbergClass (P i) := fun i => (hPP i).1
  choose _GP mP gP hFEP using fun i => (hPS i).2.2.2
  have hrle := cor_factor_count hF hr hl' hFE htriv hPP hprod
  have hN := sum_order_mul_le hF hr hl' hFE hord htriv hPP hprod hFEP
  obtain ⟨T₀, -, hT⟩ := eventually_sum_order_ge
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have h1 := hT (max T₀ 3) (le_max_left _ _)
    have h2 := hN (max T₀ 3)
    simp only [univ_eq_empty, sum_empty] at h2
    have h3 : (3 : ℝ) ≤ max T₀ 3 := le_max_right _ _
    have hlog : 0 < Real.log (max T₀ 3) := Real.log_pos (by linarith)
    have : 0 < max T₀ 3 * Real.log (max T₀ 3) / (8 * Real.pi) := by positivity
    linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hne : Nonempty (Fin r) := ⟨⟨0, hrpos⟩⟩
  have hchoice : ∀ n : ℕ, ∃ i : Fin r, T₀ ≤ n →
      39 * ((n : ℝ) * Real.log n / (8 * Real.pi)) / r ≤
        ∑ ρ ∈ (zetaZeros_finite n).toFinset with 2 ≤ analyticOrderNatAt (gP i) ρ,
          (analyticOrderNatAt (gP i) ρ : ℝ) := by
    intro n
    by_cases hn : T₀ ≤ (n : ℝ)
    · by_contra hcon
      push Not at hcon
      have hlt := sum_lt_sum_of_nonempty univ_nonempty fun i _ => (hcon i).2
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hrR.ne'] at hlt
      linarith [hT n hn, hN n]
    · exact ⟨⟨0, hrpos⟩, fun h => absurd h hn⟩
  choose f hf using hchoice
  obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hset : (f ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hinf
  have hA : {n : ℕ | 13 / (240 * Real.pi) * n * Real.log n ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ n ∧
        2 ≤ analyticOrderNatAt (gP i₀) ρ), (analyticOrderNatAt (gP i₀) ρ : ℝ)}.Infinite := by
    refine (hset.sdiff (Set.finite_Iio ⌈T₀⌉₊)).mono ?_
    rintro n ⟨hn, hnT⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
    simp only [Set.mem_Iio, not_lt] at hnT
    have hfn := hf n (Nat.ceil_le.mp hnT)
    rw [hn] at hfn
    have hx : 0 ≤ (n : ℝ) * Real.log n :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n)
    have hr90 : (r : ℝ) ≤ 90 := by exact_mod_cast hrle
    have hb : 8 * Real.pi * r ≤ 720 * Real.pi := by nlinarith [Real.pi_pos]
    show 13 / (240 * Real.pi) * n * Real.log n ≤ _
    rw [finsum_order_eq]
    refine le_trans ?_ hfn
    rw [show 13 / (240 * Real.pi) * (n : ℝ) * Real.log n =
      39 * (n * Real.log n) / (720 * Real.pi) by ring, mul_div_assoc', div_div]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) hrR) hb
  have hc : SelbergClass (∏ l ∈ univ.erase i₀, P l) :=
    (selbergClass_iff _).mpr
      (Selberg.SelbergClass.prod _ fun l => (selbergClass_iff _).mp (hPS l))
  have hFi : F = P i₀ * ∏ l ∈ univ.erase i₀, P l := by
    rw [mul_prod_erase univ P (mem_univ i₀), hprod]
  have hd := (cor_factor_shape hFE htriv (hPS i₀) hc hFi (hPP i₀).2.1).1
  refine ⟨P i₀, mP i₀, gP i₀, hPP i₀, fun hζ => ?_, (hFEP i₀).1, (hFEP i₀).2.2.1, ?_⟩
  · rw [hζ, degree_zeta] at hd
    norm_num at hd
  · rw [frequently_atTop]
    intro a
    obtain ⟨n, hn, han⟩ := hA.exists_gt ⌈a⌉₊
    exact ⟨n, (Nat.le_ceil a).trans (by exact_mod_cast han.le), hn⟩

theorem cor_B_both : ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    2 < Selberg.degree P ∧ Irrational (Selberg.degree P) ∧
    (∀ (G' : GammaFactor) (m' : ℕ) (g' : ℂ → ℂ), HasFunctionalEquation P G' m' g' →
      ∀ s : ℂ, s.re < 0 → g' s = 0 → ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)) ∧
    (∀ (G' : GammaFactor) (m' : ℕ) (g' : ℂ → ℂ), HasFunctionalEquation P G' m' g' →
      ∀ j, ∃ k a : ℕ, 0 < k ∧ G'.lambda j = 1 / (k * √2) ∧ G'.mu j = a / k) ∧
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ 2 ≤ analyticOrderNatAt g ρ}.Infinite ∧
    {n : ℕ | 1 / (720 * Real.pi) * n * Real.log n ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ n ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ)}.Infinite ∧
    ∃ᶠ T in atTop, 1 / (720 * Real.pi) * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ) := by
  obtain ⟨P, m, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, hA⟩ := cor_B
  refine ⟨P, m, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, hA, ?_⟩
  rw [frequently_atTop]
  intro a
  obtain ⟨n, hn, han⟩ := hA.exists_gt ⌈a⌉₊
  exact ⟨n, (Nat.le_ceil a).trans (by exact_mod_cast han.le), hn⟩

end P0022
