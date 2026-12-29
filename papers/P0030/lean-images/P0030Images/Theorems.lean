module

public import B0160

@[expose] public section

namespace P0030Images

open Finset B0160 B0160.Statements

universe u v w w'

theorem thm_abelian_images : AverageImageFiniteAbelian.{u, v, w, w'} := B0160.R0389

theorem thm_group_images : AverageImageFiniteGroups.{u, v, w, w'} := B0160.R0390

theorem prop_unit_exponent : UniformImageFiniteOrder.{u, v, w, w'} := B0160.R0391

theorem thm_groups : AverageRankFiniteGroups.{u, v, w, w'} := B0160.R0392

theorem cor_abelian_pointwise {A : Type u} [AddCommGroup A] [Fintype A] {S : Type v} [CommRing S]
    [Finite S] (hA : IsUnit (Fintype.card A : S)) {m : Type w} {n : Type w'} [Fintype m]
    [Fintype n] (F : A → Matrix m n S) (a : A) :
    (Fintype.card A : ℝ) ^ 2 * logImage (F a) ≤
      24 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
        Fintype.card A * ∑ x, logImage (F (x + a) - F x - F a) :=
  ((thm_abelian_images A S).1 hA m n F).1 a

theorem cor_abelian_mean {A : Type u} [AddCommGroup A] [Fintype A] {S : Type v} [CommRing S]
    [Finite S] (hA : IsUnit (Fintype.card A : S)) {m : Type w} {n : Type w'} [Fintype m]
    [Fintype n] (F : A → Matrix m n S) :
    (Fintype.card A : ℝ) * ∑ x, logImage (F x) ≤
      25 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) :=
  ((thm_abelian_images A S).1 hA m n F).2

theorem cor_abelian_failure {A : Type u} [AddCommGroup A] [Fintype A] {S : Type v} [CommRing S]
    [Finite S] (hA : ¬ IsUnit (Fintype.card A : S)) :
    ∃ F : A → Matrix (Fin 1) (Fin 1) S, ∀ C : ℝ,
      C * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) <
        (Fintype.card A : ℝ) * ∑ x, logImage (F x) :=
  (thm_abelian_images.{u, v, 0, 0} A S).2 hA

theorem cor_group_mean {G : Type u} [Group G] [Fintype G] {S : Type v} [CommRing S] [Finite S]
    (hG : IsUnit (Fintype.card G : S)) {m : Type w} {n : Type w'} [Fintype m] [Fintype n]
    (F : G → Matrix m n S) :
    (Fintype.card G : ℝ) * ∑ x, logImage (F x) ≤
      153 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) :=
  (thm_group_images G S).1 hG m n F

theorem cor_group_failure {G : Type u} [Group G] [Fintype G] {S : Type v} [CommRing S] [Finite S]
    (hG : ¬ IsUnit (Nat.card (Group.Abelianization G) : S)) :
    ∃ F : G → Matrix (Fin 1) (Fin 1) S, ∀ C : ℝ,
      C * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) <
        (Fintype.card G : ℝ) * ∑ x, logImage (F x) :=
  (thm_group_images.{u, v, 0, 0} G S).2 hG

theorem cor_unit_order {G : Type u} [Group G] {S : Type v} [CommRing S] [Finite S] {m : Type w}
    {n : Type w'} [Fintype m] [Fintype n] (F : G → Matrix m n S) (r : ℝ)
    (hF : ∀ x y, logImage (F (x * y) - F x - F y) ≤ r) (x : G) (hx : 0 < orderOf x)
    (hxS : IsUnit (orderOf x : S)) : logImage (F x) ≤ 25 * r :=
  prop_unit_exponent G S m n F r hF x (orderOf x) hx (pow_orderOf_eq_one x) hxS

theorem cor_char_zero (G : Type u) [Group G] [Fintype G] (k : Type v) [Field k] [CharZero k]
    (V : Type w) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (W : Type w') [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : G → V →ₗ[k] W) :
    Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
      120009 * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) :=
  (thm_groups G k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) V W F).trans
    (Nat.mul_le_mul_right _ (by norm_num))

end P0030Images
