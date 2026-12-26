module

public import P0022.Zeta

public section

namespace P0022

open B0072 Finset
open scoped ArithmeticFunction.zeta

theorem cor_degree {F : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hF : SelbergClass F) (hr : G.r = 128) (hl : ∀ j, G.lambda j = 1 / √2)
    (hFE : HasFunctionalEquation F G m g) : Selberg.degree F = 128 * √2 := by
  have hsum : ∑ j, G.lambda j = G.r * (1 / √2) := by
    rw [sum_congr rfl fun j _ => hl j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have key : 2 * (1 / √2) = √2 := by rw [mul_one_div, Real.div_sqrt]
  rw [degree_eq hF hFE]
  unfold GammaFactor.degree
  rw [hsum, hr]
  push_cast
  linear_combination 128 * key

theorem cor_factor_shape {F b c : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hFE : HasFunctionalEquation F G m g)
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    (hb : SelbergClass b) (hc : SelbergClass c) (hbc : F = b * c) (hb1 : b ≠ 1) :
    2 < Selberg.degree b ∧ Irrational (Selberg.degree b) ∧
      (∀ (Gb : GammaFactor) (mb : ℕ) (gb : ℂ → ℂ), HasFunctionalEquation b Gb mb gb →
        ∀ s : ℂ, s.re < 0 → gb s = 0 → ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)) ∧
      ∀ (Gb : GammaFactor) (mb : ℕ) (gb : ℂ → ℂ), HasFunctionalEquation b Gb mb gb →
        ∀ j, ∃ k : ℕ, 0 < k ∧ Gb.lambda j = 1 / (k * √2) := by
  have hzb : ∀ (Gb : GammaFactor) (mb : ℕ) (gb : ℂ → ℂ), HasFunctionalEquation b Gb mb gb →
      ∀ s : ℂ, s.re < 0 → gb s = 0 → ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ) :=
    fun _ _ _ hbFE s hs h0 => (htriv s hs).mp (eq_zero_of_factor_eq_zero hFE.1 hFE.2.2.1 hc
      hbc hbFE (ne_one_of_re_ne (hs.trans one_pos).ne) h0)
  have hzb' : ∀ (Gb : GammaFactor) (mb : ℕ) (gb : ℂ → ℂ), HasFunctionalEquation b Gb mb gb →
      ∀ s : ℂ, s.re < 0 → gb s = 0 → ∃ n : ℕ, s = ((-(n * √2) : ℝ) : ℂ) :=
    fun _ _ _ hbFE s hs h0 => by
      obtain ⟨n, -, hn⟩ := hzb _ _ _ hbFE s hs h0
      exact ⟨n, hn⟩
  have hw : ∀ (Gb : GammaFactor) (mb : ℕ) (gb : ℂ → ℂ), HasFunctionalEquation b Gb mb gb →
      ∀ j, ∃ k : ℕ, 0 < k ∧ Gb.lambda j = 1 / (k * √2) :=
    fun _ _ _ hbFE => exists_nat_inv_of_trivial_zeros hbFE (hzb' _ _ _ hbFE)
  have hz : ∀ s : ℂ, s.re < 0 → g s = 0 → ∃ n : ℕ, s = ((-(n * √2) : ℝ) : ℂ) :=
    fun s hs h0 => by
      obtain ⟨n, -, hn⟩ := (htriv s hs).mp h0
      exact ⟨n, hn⟩
  obtain ⟨Gb, mb, gb, hbFE⟩ := hb.2.2.2
  have h2 : 2 < Gb.degree :=
    two_lt_degree_of_factor F b c m g hFE.1 hFE.2.2.1 hz hb hc hbc hb1 Gb mb gb hbFE
  choose k hk hlk using hw Gb mb gb hbFE
  have hsum : Gb.degree = √2 * ((∑ j, (1 / (k j : ℚ)) : ℚ) : ℝ) := by
    unfold GammaFactor.degree
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : √2 ≠ 0 := by positivity
    have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk j).ne'
    rw [hlk j]
    calc 2 * (1 / (k j * √2)) = (√2 * √2) * (1 / (k j * √2)) := by
          rw [Real.mul_self_sqrt zero_le_two]
      _ = √2 * (1 / k j) := by field_simp
  have hq : (∑ j, (1 / (k j : ℚ)) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, mul_zero] at hsum
    linarith
  have hirr : Irrational Gb.degree := hsum ▸ irrational_sqrt_two.mul_ratCast hq
  rw [degree_eq hb hbFE]
  exact ⟨h2, hirr, hzb, hw⟩

theorem cor_factor_gamma {F b c : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hFE : HasFunctionalEquation F G m g)
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    (hb : SelbergClass b) (hc : SelbergClass c) (hbc : F = b * c) (hb1 : b ≠ 1)
    {Gb : GammaFactor} {mb : ℕ} {gb : ℂ → ℂ} (hbFE : HasFunctionalEquation b Gb mb gb)
    (j : Fin Gb.r) :
    ∃ k a : ℕ, 0 < k ∧ Gb.lambda j = 1 / (k * √2) ∧ Gb.mu j = a / k := by
  obtain ⟨-, -, hzb, hw⟩ := cor_factor_shape hFE htriv hb hc hbc hb1
  obtain ⟨k, hk, hkj⟩ := hw Gb mb gb hbFE j
  have hB := (hasFunctionalEquation_iff b Gb mb gb).mp hbFE
  have hl := Gb.lambda_pos j
  have hμ := Gb.mu_re_nonneg j
  have hl0 : (Gb.lambda j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hsq : √2 ≠ 0 := by positivity
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  set s : ℂ := -(Gb.mu j + ((1 : ℕ) : ℂ)) / Gb.lambda j with hs
  have hre : s.re < 0 := by
    simp only [hs, Complex.div_ofReal_re, Complex.neg_re, Complex.add_re,
      Complex.natCast_re]
    exact div_neg_of_neg_of_pos (by norm_num; linarith) hl
  have hpole : Gb.toArchimedean.weight j * s + Gb.toArchimedean.shift j = -((1 : ℕ) : ℂ) := by
    change (Gb.lambda j : ℂ) * s + Gb.mu j = -((1 : ℕ) : ℂ)
    rw [hs, mul_div_cancel₀ _ hl0]
    ring
  obtain ⟨n, -, hsn⟩ := hzb Gb mb gb hbFE s hre (hB.zero_of_pole j hre 1 hpole)
  have h1 : s * (Gb.lambda j : ℂ) = -(Gb.mu j + ((1 : ℕ) : ℂ)) := by
    rw [hs, div_mul_cancel₀ _ hl0]
  have hr : (-((n : ℝ) * √2)) * (1 / ((k : ℝ) * √2)) = -((n : ℝ) / k) := by
    rw [mul_one_div, neg_div, mul_div_mul_right _ _ hsq]
  have h2 : -(Gb.mu j + ((1 : ℕ) : ℂ)) = (((-((n : ℝ) / k)) : ℝ) : ℂ) := by
    rw [← h1, hsn, hkj, ← Complex.ofReal_mul, hr]
  push_cast at h2
  have h3' : Gb.mu j = (n : ℂ) / k - 1 := by linear_combination -h2
  have h3 : Gb.mu j = (((n : ℝ) / k - 1 : ℝ) : ℂ) := by
    rw [h3', Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast, Complex.ofReal_one]
  rw [h3, Complex.ofReal_re] at hμ
  have hkn' : (k : ℝ) ≤ n := by
    have := (le_div_iff₀ hkR).mp (by linarith : (1 : ℝ) ≤ n / k)
    linarith
  have hkn : k ≤ n := by exact_mod_cast hkn'
  refine ⟨k, n - k, hk, hkj, ?_⟩
  rw [h3', Nat.cast_sub hkn, sub_div, div_self hk0]

theorem cor_weight_ne_half {F : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hF : SelbergClass F) (hr : G.r = 128) (hl : ∀ j, G.lambda j = 1 / √2)
    (hFE : HasFunctionalEquation F G m g)
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    {G' : GammaFactor} {m' : ℕ} {g' : ℂ → ℂ} (hFE' : HasFunctionalEquation F G' m' g') :
    ∃ j, G'.lambda j ≠ 1 / 2 := by
  have h1 : SelbergClass (1 : ArithmeticFunction ℂ) :=
    (selbergClass_iff _).mpr Selberg.SelbergClass.one
  have hdF := cor_degree hF hr hl hFE
  have hpos : (0 : ℝ) < 128 * √2 := by positivity
  have hF1 : F ≠ 1 := by
    intro h
    rw [h, degree_one] at hdF
    linarith
  obtain ⟨-, -, -, hw⟩ := cor_factor_shape hFE htriv hF h1 (mul_one F).symm hF1
  have hrpos : 0 < G'.r := by
    by_contra h0
    have h0' : G'.r = 0 := by omega
    have : IsEmpty (Fin G'.r) := by
      rw [h0']
      infer_instance
    have hd : G'.degree = 0 := by
      simp only [GammaFactor.degree, univ_eq_empty, sum_empty, mul_zero]
    rw [degree_eq hF hFE', hd] at hdF
    linarith
  obtain ⟨k, hk, hkj⟩ := hw G' m' g' hFE' ⟨0, hrpos⟩
  refine ⟨⟨0, hrpos⟩, fun h => ?_⟩
  rw [hkj, one_div, one_div, inv_inj] at h
  exact (irrational_sqrt_two.natCast_mul hk.ne').ne_nat 2 (by exact_mod_cast h)

theorem cor_zeta_not_dvd {F : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hFE : HasFunctionalEquation F G m g)
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    {b : ArithmeticFunction ℂ} (hb : SelbergClass b) : F ≠ (ζ : ArithmeticFunction ℂ) * b := by
  intro h
  have h2 := (cor_factor_shape hFE htriv selbergClass_zeta hb h zeta_ne_one).1
  rw [degree_zeta] at h2
  norm_num at h2

theorem cor_no_trivial_zeros {g : ℂ → ℂ}
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    {n : ℕ} (hn : 0 < n) : g ((-(2 * n) : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hre : (((-(2 * n) : ℝ) : ℂ)).re < 0 := by
    rw [Complex.ofReal_re]
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  obtain ⟨k, hk, he⟩ := (htriv _ hre).mp h0
  exact (irrational_sqrt_two.natCast_mul hk.ne').ne_nat (2 * n)
    (by push_cast; linarith [Complex.ofReal_injective he])

theorem cor_factor_count {F : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}
    (hF : SelbergClass F) (hr : G.r = 128) (hl : ∀ j, G.lambda j = 1 / √2)
    (hFE : HasFunctionalEquation F G m g)
    (htriv : ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ)))
    {r : ℕ} {P : Fin r → ArithmeticFunction ℂ} (hP : ∀ i, IsPrimitive (P i))
    (hprod : ∏ i, P i = F) : r ≤ 90 := by
  have hPS : ∀ i, SelbergClass (P i) := fun i => (hP i).1
  have hdeg : ∀ i, 2 < Selberg.degree (P i) := by
    intro i
    have hc : SelbergClass (∏ l ∈ univ.erase i, P l) :=
      (selbergClass_iff _).mpr
        (Selberg.SelbergClass.prod _ fun l => (selbergClass_iff _).mp (hPS l))
    have hFi : F = P i * ∏ l ∈ univ.erase i, P l := by
      rw [mul_prod_erase univ P (mem_univ i), hprod]
    exact (cor_factor_shape hFE htriv (hPS i) hc hFi (hP i).2.1).1
  have hsum : ∑ i, Selberg.degree (P i) = 128 * √2 := by
    rw [← degree_finset_prod univ hPS, hprod, cor_degree hF hr hl hFE]
  have h2 : ∑ _i : Fin r, (2 : ℝ) ≤ ∑ i, Selberg.degree (P i) :=
    sum_le_sum fun i _ => (hdeg i).le
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at h2
  have hs : √2 < 71 / 50 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h91 : (r : ℝ) < 91 := by linarith
  have h91' : r < 91 := by exact_mod_cast h91
  omega

theorem cor_A : ∃ (F : ArithmeticFunction ℂ) (G : GammaFactor) (g : ℂ → ℂ), SelbergClass F ∧
    G.r = 128 ∧ (∀ j, G.lambda j = 1 / √2 ∧ G.mu j = 0) ∧ G.omega = 1 ∧
    HasFunctionalEquation F G 128 g ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ) ∧
    (∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ))) ∧
    Selberg.degree F = 128 * √2 ∧
    (∀ b : ArithmeticFunction ℂ, SelbergClass b → F ≠ (ζ : ArithmeticFunction ℂ) * b) ∧
    (∀ n : ℕ, 0 < n → g ((-(2 * n) : ℝ) : ℂ) ≠ 0) ∧
    ∀ (r : ℕ) (P : Fin r → ArithmeticFunction ℂ), (∀ i, IsPrimitive (P i)) →
      ∏ i, P i = F → r ≤ 90 := by
  obtain ⟨F, G, g, hF, hr, hl, ho, hFE, hord, htriv⟩ := thm_A
  have hl' : ∀ j, G.lambda j = 1 / √2 := fun j => (hl j).1
  exact ⟨F, G, g, hF, hr, hl, ho, hFE, hord, htriv, cor_degree hF hr hl' hFE,
    fun _ hb => cor_zeta_not_dvd hFE htriv hb, fun _ hn => cor_no_trivial_zeros htriv hn,
    fun _ _ hP hprod => cor_factor_count hF hr hl' hFE htriv hP hprod⟩

end P0022
