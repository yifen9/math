module

public import P0051.Degree
public import P0051.Covers
public import Mathlib.Analysis.Real.Pi.Wallis

@[expose] public section

namespace P0051

open B0162 B0162.Statements Finset Module

noncomputable section

variable {m n : ℕ}

theorem cor_quotient_all (C : Finset (Fin n → ZMod 2)) (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hU : ∀ x, ∃ c ∈ C, x - c ∈ U)
    (π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - finrank (ZMod 2) U) → ZMod 2))
    (hsurj : Function.Surjective π) (hker : LinearMap.ker π = U) :
    ∀ y, ∃ c ∈ C, π c = y := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨c, hc, hxc⟩ := hU x
  refine ⟨c, hc, (map_eq_map_iff hker c x).2 ?_⟩
  rw [← neg_sub]
  exact U.neg_mem hxc

open Classical in
theorem cor_good_subspace_all (d t : ℕ) (ε δ : ℝ) (C : Finset (Fin n → ZMod 2)) (hd : 1 ≤ d)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : IsCommonZeroSet d C)
    (hne : C.Nonempty)
    (ht : (n : ℝ) - Real.logb 2 C.card + 32 * (d * Real.logb 2 (2 + ((n : ℝ) -
      Real.logb 2 C.card) / d) + Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ)) ≤ t)
    (htn : t ≤ n) :
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), finrank (ZMod 2) U = t ∧
      ∀ π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - t) → ZMod 2), Function.Surjective π →
        LinearMap.ker π = U → (∀ y, ∃ c ∈ C, π c = y) ∧
        ∀ y, (1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) ≤
            ((C.filter fun c => π c = y).card : ℝ) ∧
          ((C.filter fun c => π c = y).card : ℝ) ≤
            (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) := by
  obtain ⟨U, hUt, π₀, hker₀, -, hcov₀, hload₀⟩ :=
    cor_good_subspace d t ε δ C hd hε hε' hδ hδ' hC hne ht htn
  refine ⟨U, hUt, fun π hsurj hker => ?_⟩
  have hfib : ∀ x, C.filter (fun c => π c = π x) = C.filter (fun c => π₀ c = π₀ x) := fun x =>
    Finset.filter_congr fun c _ => by rw [map_eq_map_iff hker, map_eq_map_iff hker₀]
  have hloads : ∀ y, (1 - ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) ≤
        ((C.filter fun c => π c = y).card : ℝ) ∧
      ((C.filter fun c => π c = y).card : ℝ) ≤
        (1 + ε) * (2 : ℝ) ^ ((t : ℝ) - ((n : ℝ) - Real.logb 2 C.card)) := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hfib x]
    exact hload₀ (π₀ x)
  refine ⟨fun y => ?_, hloads⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨c, hc, hcx⟩ := hcov₀ (π₀ x)
  exact ⟨c, hc, (map_eq_map_iff hker c x).2 ((map_eq_map_iff hker₀ c x).1 hcx)⟩

theorem cor_degree_exponent {d : ℕ} (hd : 1 ≤ d) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2)
    (hM : IsCompletion A M) (hf : Consistent A f) (hdeg : ∀ i, HasDegreeAtMost d (f i))
    (hpos : 0 < (solutions M f).card) :
    ((solutions M f).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - (minRank A : ℝ) ^ ((1 : ℝ) / d) / (51 * Real.exp 1)) := by
  have hLpos : (0 : ℝ) < (solutions M f).card := by exact_mod_cast hpos
  suffices hs : (minRank A : ℝ) ^ ((1 : ℝ) / d) / (51 * Real.exp 1) ≤
      n - Real.logb 2 (solutions M f).card by
    rw [← Real.logb_le_iff_le_rpow (by norm_num) hLpos]
    linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h51 : 1 ≤ 51 * Real.exp 1 := by linarith
  obtain ⟨-, -, h1, h2⟩ := thm_density.1 m n A
  rcases Nat.lt_or_ge (minRank A) 2 with hr | hr
  · rcases Nat.lt_or_ge (minRank A) 1 with hr1 | hr1
    · have h0 : minRank A = 0 := by omega
      rw [h0, Nat.cast_zero, Real.zero_rpow (one_div_pos.2 (by linarith)).ne', zero_div]
      have := le_sub_logb_card (k := 0) hpos (by simpa using card_solutions_le M f)
      simpa using this
    · have h1' : minRank A = 1 := by omega
      rw [h1', Nat.cast_one, Real.one_rpow]
      have h3 := le_sub_logb_card (k := 1) hpos (by simpa using (h1 hr1).2 M f hM hf)
      have h4 : 1 / (51 * Real.exp 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      push_cast at h3
      linarith
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · have hd1 : d = 1 := by omega
    subst hd1
    have hdeg1 : ∀ i, HasDegreeAtMost 1 (f i) := hdeg
    have h3 := le_sub_logb_card (k := minRank A) hpos
      (by rw [mul_comm]; exact cor_affine A M f hM hf hdeg1)
    rw [Nat.cast_one, div_one, Real.rpow_one]
    have hr0 : (0 : ℝ) ≤ minRank A := Nat.cast_nonneg _
    have : (minRank A : ℝ) / (51 * Real.exp 1) ≤ minRank A := div_le_self hr0 h51
    linarith
  have hs2 := le_sub_logb_card (k := 2) hpos (by simpa using (h2 hr).2 M f hM hf)
  push_cast at hs2
  have hb := (thm_degree.1 d m n A M f hd hM hf hdeg).1 hpos
  dsimp only at hb
  set S := (n : ℝ) - Real.logb 2 (solutions M f).card with hS
  have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hSd0 : 0 ≤ S / d := div_nonneg (by linarith) (by linarith)
  have hX : 0 ≤ 34 * Real.exp 1 * (2 + S / d) := mul_nonneg (by positivity) (by linarith)
  have hroot : (minRank A : ℝ) ^ ((1 : ℝ) / d) ≤ 34 * Real.exp 1 * (2 + S / d) := by
    calc (minRank A : ℝ) ^ ((1 : ℝ) / d) ≤
          ((34 * Real.exp 1 * (2 + S / d)) ^ d) ^ ((1 : ℝ) / d) :=
          Real.rpow_le_rpow (by positivity) hb.2 (by positivity)
      _ = 34 * Real.exp 1 * (2 + S / d) := by
          rw [one_div, Real.pow_rpow_inv_natCast hX (by omega)]
  have hSd : S / d ≤ S / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hd2R
  have hS2 : 34 * (2 + S / d) ≤ 51 * S := by linarith
  have hfin := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ Real.exp 1)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem wallis_centralBinom (k : ℕ) :
    Real.Wallis.W k * (k.centralBinom : ℝ) ^ 2 * (2 * k + 1) = 2 ^ (4 * k) := by
  have hf : ((2 * k).factorial : ℝ) = k.centralBinom * k.factorial * k.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h.symm
  have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < k.centralBinom := by exact_mod_cast Nat.centralBinom_pos k
  have h3 : (0 : ℝ) < 2 * k + 1 := by positivity
  rw [Real.Wallis.W_eq_factorial_ratio, hf, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (mul_pos (pow_pos (mul_pos (mul_pos h2 h1) h1) 2) h3).ne']
  ring

theorem centralBinom_sq_mul_pi_le (k : ℕ) :
    (k.centralBinom : ℝ) ^ 2 * Real.pi * k ≤ 2 ^ (4 * k) := by
  have hW := Real.Wallis.le_W k
  have he := wallis_centralBinom k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc0 : (0 : ℝ) ≤ (k.centralBinom : ℝ) ^ 2 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3 := mul_le_mul_of_nonneg_right hW
    (show (0 : ℝ) ≤ (k.centralBinom : ℝ) ^ 2 * (2 * k + 1) by positivity)
  have h4 : Real.Wallis.W k * ((k.centralBinom : ℝ) ^ 2 * (2 * k + 1)) = 2 ^ (4 * k) := by
    rw [← he]
    ring
  rw [h4] at h3
  have hk2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have h5 : (2 * (k : ℝ) + 1) / (2 * k + 2) * (Real.pi / 2) *
      ((k.centralBinom : ℝ) ^ 2 * (2 * k + 1)) =
      (k.centralBinom : ℝ) ^ 2 * Real.pi * (2 * k + 1) ^ 2 / (4 * (k + 1)) := by
    field_simp
    ring
  rw [h5, div_le_iff₀ (by positivity)] at h3
  have h2 : (k : ℝ) * (4 * (k + 1)) ≤ (2 * k + 1) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (2 * k + 1) ^ 2 := by positivity
  have h6 : (k.centralBinom : ℝ) ^ 2 * Real.pi * k * (2 * k + 1) ^ 2 ≤
      2 ^ (4 * k) * (2 * k + 1) ^ 2 := by
    have h7 : (0 : ℝ) ≤ 2 ^ (4 * k) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h7, mul_le_mul_of_nonneg_left h3 hk]
  exact le_of_mul_le_mul_right h6 hpos

theorem choose_middle_sq_mul_pi_le (N : ℕ) :
    (N.choose (N / 2) : ℝ) ^ 2 * N * Real.pi ≤ 2 * 4 ^ N := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [show 2 * k / 2 = k by omega, ← Nat.centralBinom_eq_two_mul_choose]
    have h := centralBinom_sq_mul_pi_le k
    have e : (4 : ℝ) ^ (2 * k) = 2 ^ (4 * k) := by
      rw [pow_mul, pow_mul]
      norm_num
    push_cast
    rw [e]
    linarith
  · rw [show (2 * k + 1) / 2 = k by omega]
    have hc : (k + 1).centralBinom = 2 * (2 * k + 1).choose k := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
        Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have h := centralBinom_sq_mul_pi_le (k + 1)
    rw [hc] at h
    have e : (2 : ℝ) ^ (4 * (k + 1)) = 4 * 4 ^ (2 * k + 1) := by
      rw [show 4 * (k + 1) = 2 * (2 * k + 1) + 2 by ring, pow_add, pow_mul]
      norm_num
      ring
    rw [e] at h
    push_cast at h ⊢
    have hc0 : (0 : ℝ) ≤ ((2 * k + 1).choose k : ℝ) ^ 2 * Real.pi := by positivity
    nlinarith

theorem choose_middle_mul_sqrt_le_pi (N : ℕ) :
    (N.choose (N / 2) : ℝ) * Real.sqrt N ≤ 2 ^ N * Real.sqrt (2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h := choose_middle_sq_mul_pi_le N
  have hsq : ((N.choose (N / 2) : ℝ) * Real.sqrt N) ^ 2 ≤
      ((2 : ℝ) ^ N * Real.sqrt (2 / Real.pi)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (by positivity)]
    have e : ((2 : ℝ) ^ N) ^ 2 = 4 ^ N := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e, mul_div_assoc', le_div_iff₀ hpi]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

theorem cor_binomial_tail (N ρ : ℕ) (h : 2 * ρ + 1 ≤ N) :
    1 / 4 - Real.sqrt (2 / Real.pi) * ((N - 2 * ρ - 1 : ℕ) : ℝ) / (4 * Real.sqrt N) ≤
      (∑ j ∈ range (ρ + 1), (N.choose j : ℝ)) / 2 ^ (N + 1) := by
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have h1 := two_pow_le_sum_choose N ρ h
  have h1' : (2 : ℝ) ^ N ≤ 2 * ∑ j ∈ range (ρ + 1), (N.choose j : ℝ) +
      ((N - 2 * ρ - 1 : ℕ) : ℝ) * (N.choose (N / 2) : ℝ) := by exact_mod_cast h1
  have h2 := choose_middle_mul_sqrt_le_pi N
  set D := ((N - 2 * ρ - 1 : ℕ) : ℝ) with hD
  set S := ∑ j ∈ range (ρ + 1), (N.choose j : ℝ) with hS
  set C := (N.choose (N / 2) : ℝ) with hC
  set q := Real.sqrt (2 / Real.pi) with hq
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have h3 : D * C * Real.sqrt N ≤ D * (2 ^ N * q) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hD0
  rw [pow_succ]
  have hA : 0 ≤ S / (2 ^ N * 2) + D * C / (4 * 2 ^ N) - 1 / 4 := by
    have e : S / (2 ^ N * 2) + D * C / (4 * 2 ^ N) - 1 / 4 =
        (2 * S + D * C - 2 ^ N) / (4 * 2 ^ N) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  have hB : D * C / (4 * 2 ^ N) ≤ q * D / (4 * Real.sqrt N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

theorem factorial_ratio_le (e : ℕ) :
    27 ^ (e + 1) * ((2 * e + 1).factorial * (2 * e + 3).factorial) ≤
      16 ^ (e + 1) * ((3 * e + 4).factorial * e.factorial) := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = 2 * e + 3 by ring, show 2 * (e + 1) + 3 = 2 * e + 5 by ring,
      show 3 * (e + 1) + 4 = 3 * e + 7 by ring]
    have a1 : (2 * e + 3).factorial = (2 * e + 3) * ((2 * e + 2) * (2 * e + 1).factorial) := by
      rw [show 2 * e + 3 = (2 * e + 2) + 1 by ring, Nat.factorial_succ (2 * e + 2),
        show 2 * e + 2 = (2 * e + 1) + 1 by ring, Nat.factorial_succ (2 * e + 1)]
    have a2 : (2 * e + 5).factorial = (2 * e + 5) * ((2 * e + 4) * (2 * e + 3).factorial) := by
      rw [show 2 * e + 5 = (2 * e + 4) + 1 by ring, Nat.factorial_succ (2 * e + 4),
        show 2 * e + 4 = (2 * e + 3) + 1 by ring, Nat.factorial_succ (2 * e + 3)]
    have a3 : (3 * e + 7).factorial =
        (3 * e + 7) * ((3 * e + 6) * ((3 * e + 5) * (3 * e + 4).factorial)) := by
      rw [show 3 * e + 7 = (3 * e + 6) + 1 by ring, Nat.factorial_succ (3 * e + 6),
        show 3 * e + 6 = (3 * e + 5) + 1 by ring, Nat.factorial_succ (3 * e + 5),
        show 3 * e + 5 = (3 * e + 4) + 1 by ring, Nat.factorial_succ (3 * e + 4)]
    have a4 : (e + 1).factorial = (e + 1) * e.factorial := Nat.factorial_succ e
    have hpq : 27 * ((2 * e + 2) * (2 * e + 3) * (2 * e + 4) * (2 * e + 5)) +
        60 * (e + 1) * (e + 2) =
        16 * ((3 * e + 5) * (3 * e + 6) * (3 * e + 7) * (e + 1)) := by ring
    have hpq' : 27 * ((2 * e + 2) * (2 * e + 3) * (2 * e + 4) * (2 * e + 5)) ≤
        16 * ((3 * e + 5) * (3 * e + 6) * (3 * e + 7) * (e + 1)) := by omega
    rw [a1, a2, a3, a4]
    calc 27 ^ (e + 1 + 1) * ((2 * e + 3) * ((2 * e + 2) * (2 * e + 1).factorial) *
          ((2 * e + 5) * ((2 * e + 4) * (2 * e + 3).factorial))) =
        (27 * ((2 * e + 2) * (2 * e + 3) * (2 * e + 4) * (2 * e + 5))) *
          (27 ^ (e + 1) * ((2 * e + 1).factorial * (2 * e + 3).factorial)) := by ring
      _ ≤ (16 * ((3 * e + 5) * (3 * e + 6) * (3 * e + 7) * (e + 1))) *
          (16 ^ (e + 1) * ((3 * e + 4).factorial * e.factorial)) := Nat.mul_le_mul hpq' ih
      _ = 16 ^ (e + 1 + 1) * ((3 * e + 7) * ((3 * e + 6) * ((3 * e + 5) *
          (3 * e + 4).factorial)) * ((e + 1) * e.factorial)) := by ring

theorem ascFactorial_le_descFactorial (e : ℕ) :
    27 ^ (e + 1) * (e + 1).ascFactorial (e + 1) ≤
      16 ^ (e + 1) * (3 * e + 4).descFactorial (e + 1) := by
  have h1 := Nat.factorial_mul_ascFactorial e (e + 1)
  have h2 := Nat.factorial_mul_descFactorial (show e + 1 ≤ 3 * e + 4 by omega)
  rw [show e + (e + 1) = 2 * e + 1 by ring] at h1
  rw [show 3 * e + 4 - (e + 1) = 2 * e + 3 by omega] at h2
  have h := factorial_ratio_le e
  rw [← h1, ← h2] at h
  have hpos : 0 < e.factorial * (2 * e + 3).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 27 ^ (e + 1) * (e + 1).ascFactorial (e + 1) * (e.factorial * (2 * e + 3).factorial) =
        27 ^ (e + 1) * (e.factorial * (e + 1).ascFactorial (e + 1) * (2 * e + 3).factorial) := by
        ring
    _ ≤ 16 ^ (e + 1) * ((2 * e + 3).factorial * (3 * e + 4).descFactorial (e + 1) *
        e.factorial) := h
    _ = _ := by ring

theorem pow_mul_descFactorial_le (e l : ℕ) (hl : 4 * (e + 1) ≤ l) :
    l ^ (e + 1) * (3 * e + 4).descFactorial (e + 1) ≤
      (4 * (e + 1)) ^ (e + 1) * (l - e).descFactorial (e + 1) := by
  have hc : ∀ (c : ℕ) (g : ℕ → ℕ), c ^ (e + 1) * ∏ i ∈ range (e + 1), g i =
      ∏ i ∈ range (e + 1), (c * g i) := by
    intro c g
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, hc, hc]
  refine Finset.prod_le_prod fun i hi => ?_
  have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hi'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show 3 * (i + v) + 4 - i = 2 * i + 3 * v + 4 by omega,
    show 4 * (i + v + 1) + r - (i + v) - i = 2 * i + 3 * v + 4 + r by omega]
  nlinarith [Nat.mul_le_mul_left r (show 2 * i + 3 * v + 4 ≤ 4 * i + 4 * v + 4 by omega)]

theorem pow_mul_choose_le (e l : ℕ) (hl : 4 * (e + 1) ≤ l) :
    (27 * l) ^ (e + 1) * l.choose e ≤ (64 * (e + 1)) ^ (e + 1) * l.choose (2 * e + 1) := by
  have hA : (e + 1).ascFactorial (e + 1) * l.choose (2 * e + 1) =
      (l - e).descFactorial (e + 1) * l.choose e := by
    have h1 := Nat.descFactorial_mul_descFactorial (n := l) (show e ≤ 2 * e + 1 by omega)
    rw [show 2 * e + 1 - e = e + 1 by omega, Nat.descFactorial_eq_factorial_mul_choose l e,
      Nat.descFactorial_eq_factorial_mul_choose l (2 * e + 1)] at h1
    have h2 := Nat.factorial_mul_ascFactorial e (e + 1)
    rw [show e + (e + 1) = 2 * e + 1 by ring] at h2
    refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos e) ?_
    calc e.factorial * ((e + 1).ascFactorial (e + 1) * l.choose (2 * e + 1)) =
          (2 * e + 1).factorial * l.choose (2 * e + 1) := by rw [← h2]; ring
      _ = (l - e).descFactorial (e + 1) * (e.factorial * l.choose e) := h1.symm
      _ = _ := by ring
  have hB := pow_mul_descFactorial_le e l hl
  have hC := ascFactorial_le_descFactorial e
  have hpos : 0 < (e + 1).ascFactorial (e + 1) := Nat.ascFactorial_pos e (e + 1)
  have h64 : (64 * (e + 1)) ^ (e + 1) = 16 ^ (e + 1) * (4 * (e + 1)) ^ (e + 1) := by
    rw [← mul_pow, show 16 * (4 * (e + 1)) = 64 * (e + 1) by ring]
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (27 * l) ^ (e + 1) * l.choose e * (e + 1).ascFactorial (e + 1) =
        (27 ^ (e + 1) * (e + 1).ascFactorial (e + 1)) * (l ^ (e + 1) * l.choose e) := by
        rw [mul_pow]; ring
    _ ≤ (16 ^ (e + 1) * (3 * e + 4).descFactorial (e + 1)) * (l ^ (e + 1) * l.choose e) :=
        Nat.mul_le_mul_right _ hC
    _ = 16 ^ (e + 1) * (l ^ (e + 1) * (3 * e + 4).descFactorial (e + 1)) * l.choose e := by ring
    _ ≤ 16 ^ (e + 1) * ((4 * (e + 1)) ^ (e + 1) * (l - e).descFactorial (e + 1)) * l.choose e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)
    _ = (64 * (e + 1)) ^ (e + 1) * ((l - e).descFactorial (e + 1) * l.choose e) := by
        rw [h64]; ring
    _ = _ := by rw [← hA]; ring

theorem cor_intersection_minRank (a l : ℕ) (hl : 4 * 2 ^ a ≤ l) :
    ((27 * l : ℝ) / (64 * ((2 ^ a : ℕ) : ℝ))) ^ (2 ^ a) ≤
      (minRank (intersectionMatrix l (2 ^ a)) : ℝ) := by
  have hpart := thm_degree.2 a l
  dsimp only at hpart
  obtain ⟨-, -, hn, -⟩ := hpart
  obtain ⟨e, he⟩ : ∃ e, 2 ^ a = e + 1 := ⟨2 ^ a - 1, by have := Nat.one_le_two_pow (n := a); omega⟩
  generalize minRank (intersectionMatrix l (2 ^ a)) = r at hn ⊢
  rw [he] at hn hl ⊢
  rw [show 2 * (e + 1) - 1 = 2 * e + 1 by omega, show e + 1 - 1 = e by omega] at hn
  have hkey := pow_mul_choose_le e l hl
  have hc1 : (0 : ℝ) < l.choose e := by exact_mod_cast Nat.choose_pos (by omega)
  have hkeyR : ((27 * l : ℕ) : ℝ) ^ (e + 1) * l.choose e ≤
      ((64 * (e + 1) : ℕ) : ℝ) ^ (e + 1) * l.choose (2 * e + 1) := by exact_mod_cast hkey
  have hnR : (l.choose (2 * e + 1) : ℝ) ≤ (r : ℝ) * l.choose e := by exact_mod_cast hn
  push_cast at hkeyR
  have h64 : (0 : ℝ) < (64 * ((e : ℝ) + 1)) ^ (e + 1) := by positivity
  have h3 : (27 * (l : ℝ)) ^ (e + 1) * l.choose e ≤
      (64 * ((e : ℝ) + 1)) ^ (e + 1) * (r : ℝ) * l.choose e := by
    calc _ ≤ _ := hkeyR
      _ ≤ (64 * ((e : ℝ) + 1)) ^ (e + 1) * ((r : ℝ) * l.choose e) :=
          mul_le_mul_of_nonneg_left hnR h64.le
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_right h3 hc1
  push_cast
  rw [div_pow, div_le_iff₀ h64]
  linarith

end

end P0051
