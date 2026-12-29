module

public import B0091

@[expose] public section

namespace P0030Integral

open Matrix B0091

universe u v w

theorem thm_integral_finite_groups :
    B0091.Statements.IntegralNearAdditiveFiniteGroups.{u, v, w} := B0091.R0210

theorem thm_integral_cyclic : B0091.Statements.IntegralNearAdditiveCyclic := B0091.R0211

theorem thm_sum_le_log_divisor {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : G → Matrix m n ℤ) (S : Finset ℕ) (k : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, max 0 ((∑ x, Real.log (imageCard (p ^ k p) (F x))) /
        (120009 * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ k p) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    (∑ x, ∑ y, Real.log (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
        (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2 :=
  B0091.sum_le_log_determinantalDivisor F S k hS

theorem thm_no_rank_bound :
    ¬ ∃ C : ℝ, ∀ (m n : ℕ) [NeZero m], 2 ≤ m → 1 ≤ n →
      ∀ (F : ZMod m → Matrix (Fin n) (Fin n) ℤ) (S : Finset ℕ) (k : ℕ → ℕ),
        (∀ p ∈ S, p.Prime) →
      let D : ZMod m → ZMod m → Matrix (Fin n) (Fin n) ℤ := fun x y => F (x + y) - F x - F y
      let N : ℕ → Matrix (Fin n) (Fin n) ℤ → ℝ := fun q T =>
        Real.log (Nat.card (LinearMap.range (T.map (Int.cast : ℤ → ZMod q)).mulVecLin))
      ∑ p ∈ S, max 0 ((∑ x, N (p ^ k p) (F x)) / (120009 * m) -
          (∑ x, ∑ y, N (p ^ k p) (D x y)) / (m : ℝ) ^ 2) ≤
        C * ((∑ x, ∑ y, ((D x y).map (Int.cast : ℤ → ℚ)).rank : ℝ) / (m : ℝ) ^ 2) :=
  B0091.integral_near_additive_no_rank_bound

end P0030Integral
