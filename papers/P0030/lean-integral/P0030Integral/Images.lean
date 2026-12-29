module

public import P0030Integral.Coefficient
public import P0030Integral.Loss
public import B0160

@[expose] public section

namespace P0030Integral

open Finset Matrix B0091 Multiplicative

universe u v w

section

variable {m : Type v} {n : Type w} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem log_imageCard_eq_logImage (q : ℕ) (T : Matrix m n ℤ) :
    Real.log (imageCard q T) = B0160.Statements.logImage (T.map (Int.cast : ℤ → ZMod q)) :=
  rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem map_cast_sub_sub {R : Type*} [Ring R] (X Y Z : Matrix m n ℤ) :
    (X - Y - Z).map (Int.cast : ℤ → R) =
      X.map (Int.cast : ℤ → R) - Y.map (Int.cast : ℤ → R) - Z.map (Int.cast : ℤ → R) := by
  ext i j
  simp

omit [DecidableEq m] in
theorem log_imageCard_prime_eq {l : ℕ} (hl : l.Prime) (T : Matrix m n ℤ)
    (hd : ¬ l ∣ (determinantalDivisor (rationalRank T) T).natAbs) :
    Real.log (imageCard l T) = rationalRank T * Real.log l := by
  have h1 := log_imageCard_le hl 1 T
  have h2 := sub_log_imageCard_le hl 1 T
  rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, zero_mul] at h2
  rw [pow_one, Nat.cast_one, one_mul] at h1 h2
  linarith

omit [DecidableEq m] [DecidableEq n] in
theorem log_imageCard_prime_le {l : ℕ} (hl : l.Prime) (T : Matrix m n ℤ) :
    Real.log (imageCard l T) ≤ rationalRank T * Real.log l := by
  have h1 := log_imageCard_le hl 1 T
  rwa [pow_one, Nat.cast_one, one_mul] at h1

end

theorem coprime_mean_153 {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {q : ℕ} [NeZero q]
    (hq : Nat.Coprime q (Fintype.card G)) (F : G → Matrix m n ℤ) :
    (Fintype.card G : ℝ) * ∑ x, Real.log (imageCard q (F x)) ≤
      153 * ∑ x, ∑ y, Real.log (imageCard q (F (x * y) - F x - F y)) := by
  have h := (B0160.R0390 G (ZMod q)).1 ((ZMod.isUnit_iff_coprime _ _).mpr hq.symm) m n
    (fun x => (F x).map (Int.cast : ℤ → ZMod q))
  simp only [log_imageCard_eq_logImage, map_cast_sub_sub]
  exact h

theorem coprime_abelian_25 {G : Type u} [CommGroup G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {q : ℕ} [NeZero q]
    (hq : Nat.Coprime q (Fintype.card G)) (F : G → Matrix m n ℤ) :
    (∀ a, (Fintype.card G : ℝ) ^ 2 * Real.log (imageCard q (F a)) ≤
      24 * ∑ x, ∑ y, Real.log (imageCard q (F (x * y) - F x - F y)) +
        Fintype.card G * ∑ x, Real.log (imageCard q (F (x * a) - F x - F a))) ∧
    (Fintype.card G : ℝ) * ∑ x, Real.log (imageCard q (F x)) ≤
      25 * ∑ x, ∑ y, Real.log (imageCard q (F (x * y) - F x - F y)) := by
  have hu : IsUnit (Fintype.card (Additive G) : ZMod q) := by
    rw [Fintype.card_additive]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hq.symm
  have h := (B0160.R0389 (Additive G) (ZMod q)).1 hu m n
    (fun x => (F (Additive.toMul x)).map (Int.cast : ℤ → ZMod q))
  simp only [Fintype.card_additive] at h
  have e1 : ∑ x : Additive G, B0160.Statements.logImage
      ((F (Additive.toMul x)).map (Int.cast : ℤ → ZMod q)) =
      ∑ x : G, B0160.Statements.logImage ((F x).map (Int.cast : ℤ → ZMod q)) :=
    Fintype.sum_equiv Additive.toMul _ _ fun _ => rfl
  have e2 : ∑ x : Additive G, ∑ y : Additive G, B0160.Statements.logImage
      ((F (Additive.toMul (x + y))).map (Int.cast : ℤ → ZMod q) -
        (F (Additive.toMul x)).map (Int.cast : ℤ → ZMod q) -
          (F (Additive.toMul y)).map (Int.cast : ℤ → ZMod q)) =
      ∑ x : G, ∑ y : G, B0160.Statements.logImage ((F (x * y)).map (Int.cast : ℤ → ZMod q) -
        (F x).map (Int.cast : ℤ → ZMod q) - (F y).map (Int.cast : ℤ → ZMod q)) :=
    Fintype.sum_equiv Additive.toMul _ _ fun _ =>
      Fintype.sum_equiv Additive.toMul _ _ fun _ => rfl
  have e3 : ∀ a : G, ∑ x : Additive G, B0160.Statements.logImage
      ((F (Additive.toMul (x + Additive.ofMul a))).map (Int.cast : ℤ → ZMod q) -
        (F (Additive.toMul x)).map (Int.cast : ℤ → ZMod q) -
          (F a).map (Int.cast : ℤ → ZMod q)) =
      ∑ x : G, B0160.Statements.logImage ((F (x * a)).map (Int.cast : ℤ → ZMod q) -
        (F x).map (Int.cast : ℤ → ZMod q) - (F a).map (Int.cast : ℤ → ZMod q)) := fun a =>
    Fintype.sum_equiv Additive.toMul _ _ fun _ => rfl
  simp only [log_imageCard_eq_logImage, map_cast_sub_sub]
  refine ⟨fun a => ?_, ?_⟩
  · have ha := h.1 (Additive.ofMul a)
    simp only [toMul_ofMul, e2, e3] at ha
    exact ha
  · have hm := h.2
    simp only [e1, e2] at hm
    exact hm

theorem rank_mean_219 {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) :
    (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      219 * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) := by
  have h := B0160.R0392 G ℚ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (n → ℚ) (m → ℚ)
    (fun x => ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin)
  have e : ∀ x y, ((F (x * y)).map (Int.cast : ℤ → ℚ)).mulVecLin -
      ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin - ((F y).map (Int.cast : ℤ → ℚ)).mulVecLin =
      ((F (x * y) - F x - F y).map (Int.cast : ℤ → ℚ)).mulVecLin := fun x y => by
    rw [map_cast_sub_sub]
    exact LinearMap.ext fun v => by simp
  have e' : ∀ x y, Module.finrank ℚ (LinearMap.range
      (((F (x * y)).map (Int.cast : ℤ → ℚ)).mulVecLin -
        ((F x).map (Int.cast : ℤ → ℚ)).mulVecLin - ((F y).map (Int.cast : ℤ → ℚ)).mulVecLin)) =
      rationalRank (F (x * y) - F x - F y) := fun x y =>
    congrArg (fun f : (n → ℚ) →ₗ[ℚ] (m → ℚ) => Module.finrank ℚ (LinearMap.range f)) (e x y)
  simp only [e'] at h
  have h' : Fintype.card G * ∑ x, rationalRank (F x) ≤
      219 * ∑ x, ∑ y, rationalRank (F (x * y) - F x - F y) := h
  exact_mod_cast h'

theorem exists_large_prime {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) :
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ Fintype.card G ∧
      ∀ x, ¬ l ∣ (determinantalDivisor (rationalRank (F x)) (F x)).natAbs := by
  obtain ⟨l, hle, hl⟩ := Nat.exists_infinite_primes
    (Fintype.card G + ∑ x, (determinantalDivisor (rationalRank (F x)) (F x)).natAbs + 1)
  refine ⟨l, hl, Nat.not_dvd_of_pos_of_lt Fintype.card_pos (by omega), fun x => ?_⟩
  have h1 : 1 ≤ (determinantalDivisor (rationalRank (F x)) (F x)).natAbs := by
    have := one_le_determinantalDivisor (F x)
    omega
  have h2 : (determinantalDivisor (rationalRank (F x)) (F x)).natAbs ≤
      ∑ x, (determinantalDivisor (rationalRank (F x)) (F x)).natAbs :=
    single_le_sum (f := fun x => (determinantalDivisor (rationalRank (F x)) (F x)).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
  exact Nat.not_dvd_of_pos_of_lt h1 (by omega)

theorem rank_mean_153 {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) :
    (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      153 * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) := by
  obtain ⟨l, hl, hlg, hd⟩ := exists_large_prime F
  have : NeZero l := ⟨hl.ne_zero⟩
  have h := coprime_mean_153 ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlg) F
  have hL : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl.one_lt)
  have hv : ∀ x, Real.log (imageCard l (F x)) = rationalRank (F x) * Real.log l := fun x =>
    log_imageCard_prime_eq hl _ (hd x)
  simp only [hv] at h
  have h2 : ∑ x, ∑ y, Real.log (imageCard l (F (x * y) - F x - F y)) ≤
      ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) * Real.log l :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => log_imageCard_prime_le hl _
  rw [← sum_mul] at h
  simp only [← sum_mul] at h2
  have h3 := h.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [← mul_assoc, ← mul_assoc] at h3
  exact le_of_mul_le_mul_right h3 hL

theorem rank_abelian_25 {G : Type u} [CommGroup G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) :
    (∀ a, (Fintype.card G : ℝ) ^ 2 * (rationalRank (F a) : ℝ) ≤
      24 * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) +
        Fintype.card G * ∑ x, (rationalRank (F (x * a) - F x - F a) : ℝ)) ∧
    (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      25 * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) := by
  obtain ⟨l, hl, hlg, hd⟩ := exists_large_prime F
  have : NeZero l := ⟨hl.ne_zero⟩
  have h := coprime_abelian_25 ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlg) F
  have hL : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl.one_lt)
  have hv : ∀ x, Real.log (imageCard l (F x)) = rationalRank (F x) * Real.log l := fun x =>
    log_imageCard_prime_eq hl _ (hd x)
  have h2 : ∑ x, ∑ y, Real.log (imageCard l (F (x * y) - F x - F y)) ≤
      (∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ)) * Real.log l := by
    simp only [sum_mul]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => log_imageCard_prime_le hl _
  have h3 : ∀ a, ∑ x, Real.log (imageCard l (F (x * a) - F x - F a)) ≤
      (∑ x, (rationalRank (F (x * a) - F x - F a) : ℝ)) * Real.log l := fun a => by
    rw [sum_mul]
    exact sum_le_sum fun x _ => log_imageCard_prime_le hl _
  have hg : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  refine ⟨fun a => ?_, ?_⟩
  · have ha := h.1 a
    rw [hv] at ha
    have h' : ((Fintype.card G : ℝ) ^ 2 * (rationalRank (F a) : ℝ)) * Real.log l ≤
        (24 * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) +
          Fintype.card G * ∑ x, (rationalRank (F (x * a) - F x - F a) : ℝ)) * Real.log l := by
      nlinarith [mul_le_mul_of_nonneg_left (h3 a) hg]
    exact le_of_mul_le_mul_right h' hL
  · have hm := h.2
    simp only [hv] at hm
    rw [← sum_mul] at hm
    have h' := hm.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    rw [← mul_assoc, ← mul_assoc] at h'
    exact le_of_mul_le_mul_right h' hL

theorem rank_mean_25 {G : Type u} [CommGroup G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) :
    (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      25 * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) :=
  (rank_abelian_25 F).2

theorem cor_good_prime_zero {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {c : ℝ}
    (hc : 153 ≤ c) {p : ℕ} (hp : p.Prime) (hpg : ¬ p ∣ Fintype.card G) (k : ℕ) :
    max 0 ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (c * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hq : Nat.Coprime (p ^ k) (Fintype.card G) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpg)
  have h := coprime_mean_153 hq F
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hX : 0 ≤ ∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hc0 : 0 < c := by linarith
  apply max_eq_left
  rw [sub_nonpos, div_le_div_iff₀ (mul_pos hc0 hg) (pow_pos hg 2)]
  nlinarith [mul_le_mul_of_nonneg_left h hg.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hg.le hX)]

theorem cor_good_prime_zero_abelian {G : Type u} [CommGroup G] [Fintype G] {m : Type v}
    {n : Type w} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ)
    {c : ℝ} (hc : 25 ≤ c) {p : ℕ} (hp : p.Prime) (hpg : ¬ p ∣ Fintype.card G) (k : ℕ) :
    max 0 ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (c * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hq : Nat.Coprime (p ^ k) (Fintype.card G) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpg)
  have h := (coprime_abelian_25 hq F).2
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hX : 0 ≤ ∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hc0 : 0 < c := by linarith
  apply max_eq_left
  rw [sub_nonpos, div_le_div_iff₀ (mul_pos hc0 hg) (pow_pos hg 2)]
  nlinarith [mul_le_mul_of_nonneg_left h hg.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hg.le hX)]

section Coefficient

variable {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w} [Fintype m]
  [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {c : ℝ} (hc : 0 < c)
  (hrank : (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
    c * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ))
include hc hrank

theorem cor_sum_le_height_of_rank (S : Finset ℕ) (k : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
        (c * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    9 * (∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
        (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ) :=
  (cor_sum_coefficient F hc hrank S k hS).trans (log_determinantalDivisor_le_height F)

theorem cor_prime_not_dvd_of_rank {p : ℕ} (hp : p.Prime)
    (hd : ∀ x y, ¬ (p : ℤ) ∣ determinantalDivisor (rationalRank (F (x * y) - F x - F y))
      (F (x * y) - F x - F y)) (k : ℕ) :
    (∑ x, Real.log (imageCard (p ^ k) (F x))) / (Fintype.card G : ℝ) ≤
      c * ((∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) := by
  have h := cor_local_coefficient F hc hrank hp k
  have h0 : ∀ x y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
      (F (x * y) - F x - F y)).natAbs.factorization p : ℝ) = 0 := by
    intro x y
    rw [Nat.factorization_eq_zero_of_not_dvd, Nat.cast_zero]
    intro hdvd
    exact hd x y (Int.natCast_dvd.2 hdvd)
  simp only [h0, sum_const_zero, zero_mul, zero_div] at h
  have h2 : (∑ x, Real.log (imageCard (p ^ k) (F x))) / (c * (Fintype.card G : ℝ)) ≤
      (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2 := by
    linarith [le_of_max_le_right h]
  calc (∑ x, Real.log (imageCard (p ^ k) (F x))) / (Fintype.card G : ℝ)
      = c * ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (c * (Fintype.card G : ℝ))) := by
        rw [mul_div_assoc', mul_div_mul_left _ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc.le

theorem cor_card_large_loss_of_rank (S : Finset ℕ) (k : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime)
    {t : ℝ} (ht : 0 < t) :
    ((S.filter fun p => t ≤ max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
        (c * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2)).card : ℝ) ≤
    9 * (∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
        (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ) / t := by
  have key : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, t ≤ f p) →
      (s.card : ℝ) * t ≤ ∑ p ∈ s, f p := fun s f hf => by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hf
  rw [le_div_iff₀ ht]
  refine le_trans (key _ _ ?_) (cor_sum_le_height_of_rank F hc hrank _ k ?_)
  · intro p hp
    exact (Finset.mem_filter.1 hp).2
  · intro p hp
    exact hS p (Finset.mem_filter.1 hp).1

end Coefficient

theorem cor_cyclic_chain_of_rank (m n : ℕ) [NeZero m] {c : ℝ} (hc : 0 < c)
    (hrank : (Fintype.card (Multiplicative (ZMod m)) : ℝ) * ∑ x : Multiplicative (ZMod m),
        (rationalRank (((toAdd x).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) : ℝ) ≤
      c * ∑ x : Multiplicative (ZMod m), ∑ y : Multiplicative (ZMod m),
        (rationalRank (((toAdd (x * y)).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
          ((toAdd x).val : ℤ) • 1 - ((toAdd y).val : ℤ) • 1) : ℝ)) :
    (n : ℝ) * Real.log m / (2 * c) ≤
      ∑ p ∈ m.primeFactors, max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ m.factorization p)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (c * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ m.factorization p)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) ∧
    ∑ p ∈ m.primeFactors, max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ m.factorization p)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (c * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ m.factorization p)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) ≤ (m - 1) / (2 * m) * n * Real.log m ∧
    (m - 1) / (2 * m) * n * Real.log m ≤
      9 * (∑ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2) / m ∧
    9 * (∑ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2) / m ≤ 9 * (n * Real.log m) := by
  have hcard : ((Fintype.card (Multiplicative (ZMod m)) : ℕ) : ℝ) = m := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have e1 : ∀ q : ℕ, ∑ x : Multiplicative (ZMod m), Real.log (imageCard q
      (((toAdd x).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) =
      ∑ x : ZMod m, Real.log (imageCard q ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))) :=
    fun _ => Fintype.sum_equiv toAdd _ _ fun _ => rfl
  have e2 : ∀ q : ℕ, ∑ x : Multiplicative (ZMod m), ∑ y : Multiplicative (ZMod m),
      Real.log (imageCard q (((toAdd (x * y)).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
        ((toAdd x).val : ℤ) • 1 - ((toAdd y).val : ℤ) • 1)) =
      ∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard q
        (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
          (y.val : ℤ) • 1)) :=
    fun _ => Fintype.sum_equiv toAdd _ _ fun _ => Fintype.sum_equiv toAdd _ _ fun _ => rfl
  have e3 : ∑ x : Multiplicative (ZMod m), ∑ y : Multiplicative (ZMod m),
      Real.log (determinantalDivisor (rationalRank
        (((toAdd (x * y)).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
          ((toAdd x).val : ℤ) • 1 - ((toAdd y).val : ℤ) • 1))
        (((toAdd (x * y)).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
          ((toAdd x).val : ℤ) • 1 - ((toAdd y).val : ℤ) • 1) : ℝ) =
      ∑ x : ZMod m, ∑ y : ZMod m, Real.log (determinantalDivisor (rationalRank
        (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 - (y.val : ℤ) • 1))
        (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
          (y.val : ℤ) • 1) : ℝ) :=
    Fintype.sum_equiv toAdd _ _ fun _ => Fintype.sum_equiv toAdd _ _ fun _ => rfl
  have e4 : ∑ x : Multiplicative (ZMod m), Real.log (1 + ((((toAdd x).val : ℤ) •
      (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ))ᵀ * (((toAdd x).val : ℤ) •
        (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.cast : ℤ → ℝ)).det / 2 =
      ∑ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2 :=
    Fintype.sum_equiv toAdd _ _ fun _ => rfl
  have h15 := cor_sum_coefficient (G := Multiplicative (ZMod m))
    (fun x => ((toAdd x).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) hc hrank m.primeFactors
    m.factorization fun p hp => Nat.prime_of_mem_primeFactors hp
  have h9 := log_determinantalDivisor_le_height (G := Multiplicative (ZMod m))
    (fun x => ((toAdd x).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
  simp only [hcard, e1, e2, e3] at h15
  simp only [hcard, e3, e4] at h9
  have hd := cyclic_determinantalDivisor (m := m) (n := n)
  refine ⟨cor_cyclic_lower_coefficient m n hc, h15.trans_eq hd, hd.symm.trans_le h9, ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left cyclic_height (by norm_num)

theorem cor_cyclic_chain_25 (m n : ℕ) [NeZero m] :
    (n : ℝ) * Real.log m / (2 * 25) ≤
      ∑ p ∈ m.primeFactors, max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ m.factorization p)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (25 * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ m.factorization p)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) ∧
    ∑ p ∈ m.primeFactors, max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ m.factorization p)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (25 * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ m.factorization p)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) ≤ (m - 1) / (2 * m) * n * Real.log m ∧
    (m - 1) / (2 * m) * n * Real.log m ≤
      9 * (∑ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2) / m ∧
    9 * (∑ x : ZMod m, Real.log (1 + (((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
        (Int.cast : ℤ → ℝ))ᵀ * ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map
          (Int.cast : ℤ → ℝ)).det / 2) / m ≤ 9 * (n * Real.log m) :=
  cor_cyclic_chain_of_rank m n (by norm_num)
    (rank_mean_25 fun x : Multiplicative (ZMod m) =>
      ((toAdd x).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))

theorem cor_transfer_219 {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) :
    (∀ p : ℕ, p.Prime → ∀ k : ℕ,
      max 0 ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (219 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y)).natAbs.factorization p : ℝ)) * Real.log p /
        (Fintype.card G : ℝ) ^ 2) ∧
    (∀ (S : Finset ℕ) (k : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
          (219 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      (∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2) ∧
    (∀ (S : Finset ℕ) (k : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
          (219 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      9 * (∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
          (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ)) :=
  ⟨fun _ hp k => cor_local_coefficient F (by norm_num) (rank_mean_219 F) hp k,
    fun S k hS => cor_sum_coefficient F (by norm_num) (rank_mean_219 F) S k hS,
    fun S k hS => cor_sum_le_height_of_rank F (by norm_num) (rank_mean_219 F) S k hS⟩

theorem cor_transfer_153 {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) :
    (∀ p : ℕ, p.Prime → ∀ k : ℕ,
      max 0 ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (153 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y)).natAbs.factorization p : ℝ)) * Real.log p /
        (Fintype.card G : ℝ) ^ 2) ∧
    (∀ (S : Finset ℕ) (k : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
          (153 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      (∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2) ∧
    (∀ (S : Finset ℕ) (k : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
          (153 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      9 * (∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
          (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ)) :=
  ⟨fun _ hp k => cor_local_coefficient F (by norm_num) (rank_mean_153 F) hp k,
    fun S k hS => cor_sum_coefficient F (by norm_num) (rank_mean_153 F) S k hS,
    fun S k hS => cor_sum_le_height_of_rank F (by norm_num) (rank_mean_153 F) S k hS⟩

theorem cor_transfer_25 {G : Type u} [CommGroup G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) :
    (∀ p : ℕ, p.Prime → ∀ k : ℕ,
      max 0 ((∑ x, Real.log (imageCard (p ^ k) (F x))) / (25 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y)).natAbs.factorization p : ℝ)) * Real.log p /
        (Fintype.card G : ℝ) ^ 2) ∧
    (∀ (S : Finset ℕ) (k : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
          (25 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      (∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2) ∧
    (∀ (S : Finset ℕ) (k : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
          (25 * (Fintype.card G : ℝ)) -
        (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
          (Fintype.card G : ℝ) ^ 2) ≤
      9 * (∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
          (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ)) :=
  ⟨fun _ hp k => cor_local_coefficient F (by norm_num) (rank_mean_25 F) hp k,
    fun S k hS => cor_sum_coefficient F (by norm_num) (rank_mean_25 F) S k hS,
    fun S k hS => cor_sum_le_height_of_rank F (by norm_num) (rank_mean_25 F) S k hS⟩

end P0030Integral
