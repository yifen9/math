module

public import P0030Integral.Theorems
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

namespace P0030Integral

open Matrix B0091 Multiplicative

universe u v w

theorem cor_sum_le_height {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : G → Matrix m n ℤ) (S : Finset ℕ) (k : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
        (120009 * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    9 * (∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
        (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ) :=
  (thm_sum_le_log_divisor F S k hS).trans (log_determinantalDivisor_le_height F)

theorem cor_cyclic_chain (m n : ℕ) [NeZero m] :
    (n : ℝ) * Real.log m / 240018 ≤
      ∑ p ∈ m.primeFactors, max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ m.factorization p)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (120009 * m) -
        (∑ x : ZMod m, ∑ y : ZMod m, Real.log (imageCard (p ^ m.factorization p)
          (((x + y).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - (x.val : ℤ) • 1 -
            (y.val : ℤ) • 1))) / (m : ℝ) ^ 2) ∧
    ∑ p ∈ m.primeFactors, max 0 ((∑ x : ZMod m, Real.log (imageCard (p ^ m.factorization p)
        ((x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))) / (120009 * m) -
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
  have h15 := thm_sum_le_log_divisor (G := Multiplicative (ZMod m))
    (fun x => ((toAdd x).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) m.primeFactors
    m.factorization fun p hp => Nat.prime_of_mem_primeFactors hp
  have h9 := log_determinantalDivisor_le_height (G := Multiplicative (ZMod m))
    (fun x => ((toAdd x).val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
  simp only [hcard, e1, e2, e3] at h15
  simp only [hcard, e3, e4] at h9
  have hd := cyclic_determinantalDivisor (m := m) (n := n)
  refine ⟨cyclic_sum_lower, h15.trans_eq hd, hd.symm.trans_le h9, ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left cyclic_height (by norm_num)

theorem cor_prime_not_dvd {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {p : ℕ}
    (hp : p.Prime)
    (hd : ∀ x y, ¬ (p : ℤ) ∣ determinantalDivisor (rationalRank (F (x * y) - F x - F y))
      (F (x * y) - F x - F y)) (k : ℕ) :
    (∑ x, Real.log (imageCard (p ^ k) (F x))) / (Fintype.card G : ℝ) ≤
      120009 * ((∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) := by
  have h := le_factorization_mul_log F hp k
  have h0 : ∀ x y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
      (F (x * y) - F x - F y)).natAbs.factorization p : ℝ) = 0 := by
    intro x y
    rw [Nat.factorization_eq_zero_of_not_dvd, Nat.cast_zero]
    intro hdvd
    exact hd x y (Int.natCast_dvd.2 hdvd)
  simp only [h0, Finset.sum_const_zero, zero_mul, zero_div] at h
  have h2 : (∑ x, Real.log (imageCard (p ^ k) (F x))) / (120009 * (Fintype.card G : ℝ)) ≤
      (∑ x, ∑ y, Real.log (imageCard (p ^ k) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2 := by
    linarith [le_of_max_le_right h]
  calc (∑ x, Real.log (imageCard (p ^ k) (F x))) / (Fintype.card G : ℝ)
      = 120009 * ((∑ x, Real.log (imageCard (p ^ k) (F x))) /
          (120009 * (Fintype.card G : ℝ))) := by
        rw [mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (120009 : ℝ) ≠ 0)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)

theorem cor_card_large_loss {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : G → Matrix m n ℤ) (S : Finset ℕ) (k : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) {t : ℝ}
    (ht : 0 < t) :
    ((S.filter fun p => t ≤ max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
        (120009 * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2)).card : ℝ) ≤
    9 * (∑ x, Real.log (1 + ((F x).map (Int.cast : ℤ → ℝ))ᵀ *
        (F x).map (Int.cast : ℤ → ℝ)).det / 2) / (Fintype.card G : ℝ) / t := by
  have key : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, t ≤ f p) →
      (s.card : ℝ) * t ≤ ∑ p ∈ s, f p := fun s f hf => by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hf
  rw [le_div_iff₀ ht]
  refine le_trans (key _ _ ?_) (cor_sum_le_height F _ k ?_)
  · intro p hp
    exact (Finset.mem_filter.1 hp).2
  · intro p hp
    exact hS p (Finset.mem_filter.1 hp).1

theorem cor_log_imageCard_prime {m : Type v} {n : Type w} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {p : ℕ} (hp : p.Prime) (T : Matrix m n ℤ) :
    Real.log (imageCard p T) = ((T.map (Int.cast : ℤ → ZMod p)).rank : ℝ) * Real.log p := by
  have : Fact p.Prime := ⟨hp⟩
  have h : imageCard p T = p ^ (T.map (Int.cast : ℤ → ZMod p)).rank := by
    unfold imageCard Matrix.rank
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [h, Nat.cast_pow, Real.log_pow]

theorem cor_residue_field_of_rank {G : Type u} [Group G] [Fintype G] {m : Type v}
    {n : Type w} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : G → Matrix m n ℤ) {p : ℕ} (hp : p.Prime) {C : ℝ}
    (hrank : (Fintype.card G : ℝ) * ∑ x, (((F x).map (Int.cast : ℤ → ZMod p)).rank : ℝ) ≤
      C * ∑ x, ∑ y, (((F (x * y) - F x - F y).map (Int.cast : ℤ → ZMod p)).rank : ℝ)) :
    (∑ x, Real.log (imageCard p (F x))) / (Fintype.card G : ℝ) ≤
      C * ((∑ x, ∑ y, Real.log (imageCard p (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) := by
  have hg : (0 : ℝ) < Fintype.card G := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  simp only [cor_log_imageCard_prime hp, ← Finset.sum_mul]
  rw [mul_div_assoc', div_le_div_iff₀ hg (pow_pos hg 2)]
  nlinarith [mul_le_mul_of_nonneg_right hrank (mul_nonneg hl hg.le)]

theorem cyclic_bounds_eq_zero (m n : ℕ) (h : m = 1 ∨ n = 0) :
    (n : ℝ) * Real.log m / 240018 = 0 ∧ ((m : ℝ) - 1) / (2 * m) * n * Real.log m = 0 ∧
      (n : ℝ) * Real.log m = 0 ∧ ((m : ℝ) - 1) / (2 * m) * n = 0 := by
  rcases h with rfl | rfl <;> simp

end P0030Integral
