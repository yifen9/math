module

public import P0030Integral.Theorems

@[expose] public section

namespace P0030Integral

open Matrix B0091

universe u v w

theorem cor_local_coefficient {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {C : ℝ}
    (hC : 0 < C)
    (hrank : (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      C * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ))
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    max 0 ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (C * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
        (F (x * y) - F x - F y)).natAbs.factorization p : ℝ)) * Real.log p /
      (Fintype.card G : ℝ) ^ 2 := by
  set g : ℝ := (Fintype.card G : ℝ) with hgdef
  have hg : 0 < g := by
    have : 0 < Fintype.card G := Fintype.card_pos
    rw [hgdef]
    exact_mod_cast this
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hδ : ∀ T : Matrix m n ℤ,
      0 ≤ k * rationalRank T * Real.log p - Real.log (imageCard (p ^ k) T) := fun T => by
    have := log_imageCard_le hp k T
    linarith
  refine le_trans (b := (∑ x, ∑ y, (k * rationalRank (F (x * y) - F x - F y) * Real.log p -
      Real.log (imageCard (p ^ k) (F (x * y) - F x - F y)))) / g ^ 2) ?_ ?_
  · refine max_le (div_nonneg (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => hδ _) (pow_pos hg 2).le) ?_
    have hF : ∑ x, Real.log (imageCard (p ^ k) (F x)) ≤
        k * Real.log p * ∑ x, (rationalRank (F x) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        have := log_imageCard_le hp k (F x)
        linarith
    have hkl : 0 ≤ (k : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hlp
    have hsum : ∑ x, ∑ y, (k * rationalRank (F (x * y) - F x - F y) * Real.log p -
        Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) = k * Real.log p *
        (∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ)) -
          ∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y)) := by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsum, sub_div]
    have h1 : (∑ x, Real.log (imageCard (p ^ k) (F x))) / (C * g) ≤
        k * Real.log p * (∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ)) / g ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hC hg) (pow_pos hg 2)]
      have h3 := mul_le_mul_of_nonneg_left hrank hkl
      have h2 := mul_le_mul_of_nonneg_right hF (sq_nonneg g)
      nlinarith [mul_le_mul_of_nonneg_right h3 hg.le]
    linarith
  · refine div_le_div_of_nonneg_right ?_ (pow_pos hg 2).le
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => sub_log_imageCard_le hp k _

theorem cor_sum_coefficient {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {C : ℝ}
    (hC : 0 < C)
    (hrank : (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      C * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ))
    (S : Finset ℕ) (k : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
        (C * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    (∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
        (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2 := by
  have hg : (0 : ℝ) < Fintype.card G := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  calc _ ≤ ∑ p ∈ S, (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y)).natAbs.factorization p : ℝ)) * Real.log p /
            (Fintype.card G : ℝ) ^ 2 :=
        Finset.sum_le_sum fun p hp => cor_local_coefficient F hC hrank (hS p hp) (k p)
    _ = (∑ x, ∑ y, ∑ p ∈ S, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y)).natAbs.factorization p : ℝ) * Real.log p) /
            (Fintype.card G : ℝ) ^ 2 := by
        rw [← Finset.sum_div]
        congr 1
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (pow_pos hg 2).le
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [log_determinantalDivisor_eq]
        exact sum_factorization_mul_log_le _ S

theorem cor_cyclic_prime_lower {m : ℕ} [NeZero m] (n : ℕ) {c : ℝ} (hc : 0 < c) {p k : ℕ}
    (hp : p.Prime) (hpm : p ∣ m) (hkm : p ^ k ∣ m) :
    (n : ℝ) * (k * Real.log p) / (2 * c) ≤
      max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ k)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (c * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ k)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hD : ∀ x y : ZMod m, Real.log (imageCard (p ^ k)
      (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
        (y.val : ℤ) • 1)) = 0 := by
    intro x y
    rw [smul_one_sub, imageCard_eq_one_of_dvd, Nat.cast_one, Real.log_one]
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    apply Dvd.dvd.mul_right
    rw [val_add_sub_val_sub_val]
    split_ifs
    · exact dvd_neg.2 (Int.natCast_dvd_natCast.2 hkm)
    · exact dvd_zero _
  have hF : (m : ℝ) / 2 * (n * (k * Real.log p)) ≤
      ∑ x : ZMod m,
        Real.log (imageCard (p ^ k) ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) := by
    have hU := two_mul_card_not_dvd hp hpm
    have hnn : (0 : ℝ) ≤ n * (k * Real.log p) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hlp)
    have hU' : (m : ℝ) / 2 ≤ (Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val).card := by
      have : (m : ℝ) ≤ 2 * (Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val).card := by
        exact_mod_cast hU
      linarith
    calc (m : ℝ) / 2 * (n * (k * Real.log p))
        ≤ (Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val).card * (n * (k * Real.log p)) :=
          mul_le_mul_of_nonneg_right hU' hnn
      _ = ∑ x ∈ Finset.univ.filter fun x : ZMod m => ¬ p ∣ x.val,
            Real.log (imageCard (p ^ k) ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_filter] at hx
          rw [imageCard_unit_smul_one hp hx.2]
          push_cast
          rw [← pow_mul, Real.log_pow]
          push_cast
          ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => Real.log_natCast_nonneg _
  refine le_max_of_le_right ?_
  rw [show (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ k)
      (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
        (y.val : ℤ) • 1))) = 0 from Finset.sum_eq_zero fun x _ =>
          Finset.sum_eq_zero fun y _ => hD x y, zero_div, sub_zero,
    div_le_div_iff₀ (by linarith) (mul_pos hc hmpos)]
  nlinarith [mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ 2 * c)]

theorem cor_cyclic_lower_coefficient (m n : ℕ) [NeZero m] {c : ℝ} (hc : 0 < c) :
    (n : ℝ) * Real.log m / (2 * c) ≤
      ∑ p ∈ m.primeFactors, max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ m.factorization p)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (c * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ m.factorization p)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) := by
  have hlogm : Real.log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [hlogm, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun p hp => cor_cyclic_prime_lower n hc
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) (Nat.ordProj_dvd m p)

theorem cor_no_rank_bound_prime_two {c : ℝ} (hc : 0 < c) :
    ¬ ∃ C : ℝ, ∀ (m : ℕ) [NeZero m] (j : ℕ), m = 2 ^ j → 1 ≤ j →
      ∀ F : ZMod m → Matrix (Fin 1) (Fin 1) ℤ,
      max 0 ((∑ x, Real.log (imageCard (2 ^ j) (F x))) / (c * m) -
          (∑ x, ∑ y, Real.log (imageCard (2 ^ j) (F (x + y) - F x - F y))) / (m : ℝ) ^ 2) ≤
        C * ((∑ x, ∑ y, (rationalRank (F (x + y) - F x - F y) : ℝ)) / (m : ℝ) ^ 2) := by
  rintro ⟨C, hC⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * c * |C| / Real.log 2)
  have hm : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : NeZero (2 ^ (j + 1)) := ⟨by positivity⟩
  have h := hC (2 ^ (j + 1)) (j + 1) rfl (by omega)
    (fun x => (x.val : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ))
  have h1 := cor_cyclic_prime_lower (m := 2 ^ (j + 1)) 1 hc Nat.prime_two
    (dvd_pow_self 2 (by omega)) dvd_rfl
  have h4 := cyclic_rank (m := 2 ^ (j + 1)) (n := 1)
  have key := h1.trans (h.trans_eq (congrArg (fun t => C * t) h4))
  set M : ℝ := ((2 ^ (j + 1) : ℕ) : ℝ) with hMdef
  have hM : (2 : ℝ) ≤ M := by
    rw [hMdef]
    exact_mod_cast hm
  have ht0 : 0 ≤ (M - 1) / (2 * M) := div_nonneg (by linarith) (by linarith)
  have ht1 : (M - 1) / (2 * M) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hCt : C * ((M - 1) / (2 * M) * ((1 : ℕ) : ℝ)) ≤ |C| := by
    rw [Nat.cast_one, mul_one]
    calc C * ((M - 1) / (2 * M)) ≤ |C| * ((M - 1) / (2 * M)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) ht0
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg C)
      _ = |C| := mul_one _
  have hk := key.trans hCt
  rw [div_le_iff₀ (by linarith)] at hk
  rw [div_lt_iff₀ hl2] at hj
  push_cast at hk
  nlinarith [abs_nonneg C]

theorem cor_no_rank_bound_coefficient {c : ℝ} (hc : 0 < c) :
    ¬ ∃ C : ℝ, ∀ (m n : ℕ) [NeZero m], 2 ≤ m → 1 ≤ n →
      ∀ (F : ZMod m → Matrix (Fin n) (Fin n) ℤ) (S : Finset ℕ) (k : ℕ → ℕ),
        (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) / (c * m) -
          (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x + y) - F x - F y))) / (m : ℝ) ^ 2) ≤
        C * ((∑ x, ∑ y, (rationalRank (F (x + y) - F x - F y) : ℝ)) / (m : ℝ) ^ 2) := by
  rintro ⟨C, hC⟩
  refine cor_no_rank_bound_prime_two hc ⟨C, fun m _ j hmj hj F => ?_⟩
  have h2 : 2 ≤ m := by
    rw [hmj]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h := hC m 1 h2 le_rfl F {2} (fun _ => j) fun p hp => by
    rw [Finset.mem_singleton.1 hp]
    exact Nat.prime_two
  rwa [Finset.sum_singleton] at h

end P0030Integral
