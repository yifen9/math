module

public import P0030Images.Theorems

@[expose] public section

namespace P0030Images

open Finset B0160 B0160.Statements

universe u w w'

theorem map_intCast_sub_sub {q : ℕ} {m n : Type*} (X Y Z : Matrix m n ℤ) :
    (X - Y - Z).map (Int.cast : ℤ → ZMod q) =
      X.map (Int.cast : ℤ → ZMod q) - Y.map (Int.cast : ℤ → ZMod q) -
        Z.map (Int.cast : ℤ → ZMod q) := by
  ext i j
  simp

theorem coprime_prime_pow_iff {p e N : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.Coprime (p ^ e) N ↔ ¬ p ∣ N :=
  (Nat.coprime_pow_left_iff he _ _).trans hp.coprime_iff_not_dvd

theorem cor_coprime_groups {G : Type u} [Group G] [Fintype G] {q : ℕ} [NeZero q]
    (hq : Nat.Coprime q (Fintype.card G)) {m : Type w} {n : Type w'} [Fintype m] [Fintype n]
    (F : G → Matrix m n ℤ) :
    (Fintype.card G : ℝ) * ∑ x, logImage ((F x).map (Int.cast : ℤ → ZMod q)) ≤
      153 * ∑ x, ∑ y, logImage ((F (x * y) - F x - F y).map (Int.cast : ℤ → ZMod q)) := by
  have h := cor_group_mean ((ZMod.isUnit_iff_coprime _ _).mpr hq.symm)
    (fun x => (F x).map (Int.cast : ℤ → ZMod q))
  simpa only [map_intCast_sub_sub] using h

theorem cor_coprime_abelian {A : Type u} [AddCommGroup A] [Fintype A] {q : ℕ} [NeZero q]
    (hq : Nat.Coprime q (Fintype.card A)) {m : Type w} {n : Type w'} [Fintype m] [Fintype n]
    (F : A → Matrix m n ℤ) :
    (∀ a, (Fintype.card A : ℝ) ^ 2 * logImage ((F a).map (Int.cast : ℤ → ZMod q)) ≤
      24 * ∑ x, ∑ y, logImage ((F (x + y) - F x - F y).map (Int.cast : ℤ → ZMod q)) +
        Fintype.card A * ∑ x, logImage ((F (x + a) - F x - F a).map (Int.cast : ℤ → ZMod q))) ∧
    (Fintype.card A : ℝ) * ∑ x, logImage ((F x).map (Int.cast : ℤ → ZMod q)) ≤
      25 * ∑ x, ∑ y, logImage ((F (x + y) - F x - F y).map (Int.cast : ℤ → ZMod q)) := by
  have hu : IsUnit (Fintype.card A : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hq.symm
  refine ⟨fun a => ?_, ?_⟩
  · have h := cor_abelian_pointwise hu (fun x => (F x).map (Int.cast : ℤ → ZMod q)) a
    simpa only [map_intCast_sub_sub] using h
  · have h := cor_abelian_mean hu (fun x => (F x).map (Int.cast : ℤ → ZMod q))
    simpa only [map_intCast_sub_sub] using h

theorem cor_residue_failure_groups {G : Type u} [Group G] [Fintype G] {q : ℕ} [NeZero q]
    (hq : ¬ Nat.Coprime q (Nat.card (Group.Abelianization G))) :
    ∃ F : G → Matrix (Fin 1) (Fin 1) ℤ,
      (∀ x y, (F (x * y) - F x - F y).map (Int.cast : ℤ → ZMod q) = 0) ∧
      ∀ C : ℝ, C * ∑ x, ∑ y, logImage ((F (x * y) - F x - F y).map (Int.cast : ℤ → ZMod q)) <
        (Fintype.card G : ℝ) * ∑ x, logImage ((F x).map (Int.cast : ℤ → ZMod q)) := by
  have hu : ¬ IsUnit (Nat.card (Group.Abelianization G) : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact fun h => hq h.symm
  obtain ⟨F₀, hF₀, x₀, hx₀⟩ := nonzero_additive_of_nonunit_order G (ZMod q) hu
  let F : G → Matrix (Fin 1) (Fin 1) ℤ := fun x => (F₀ x).map fun z => ((z.val : ℕ) : ℤ)
  have hred : ∀ x, (F x).map (Int.cast : ℤ → ZMod q) = F₀ x := fun x => by
    ext i j
    simp [F]
  have hD : ∀ x y, (F (x * y) - F x - F y).map (Int.cast : ℤ → ZMod q) = 0 := fun x y => by
    rw [map_intCast_sub_sub, hred, hred, hred, hF₀, add_sub_cancel_left, sub_self]
  refine ⟨F, hD, fun C => ?_⟩
  simp only [hD, logImage_zero, sum_const_zero, mul_zero, hred]
  have hpos : 0 < ∑ a, logImage (F₀ a) :=
    lt_of_lt_of_le hx₀ (single_le_sum (f := fun a => logImage (F₀ a))
      (fun a _ => logImage_nonneg _) (mem_univ x₀))
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact mul_pos hG0 hpos

theorem cor_residue_failure_abelian {A : Type u} [AddCommGroup A] [Fintype A] {q : ℕ} [NeZero q]
    (hq : ¬ Nat.Coprime q (Fintype.card A)) :
    ∃ F : A → Matrix (Fin 1) (Fin 1) ℤ,
      (∀ x y, (F (x + y) - F x - F y).map (Int.cast : ℤ → ZMod q) = 0) ∧
      ∀ C : ℝ, C * ∑ x, ∑ y, logImage ((F (x + y) - F x - F y).map (Int.cast : ℤ → ZMod q)) <
        (Fintype.card A : ℝ) * ∑ x, logImage ((F x).map (Int.cast : ℤ → ZMod q)) := by
  have hcard : Nat.card (Group.Abelianization (Multiplicative A)) = Fintype.card A := by
    rw [← Nat.card_congr (Group.Abelianization.equivOfComm (H := Multiplicative A)).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative]
  have hu : ¬ IsUnit (Nat.card (Group.Abelianization (Multiplicative A)) : ZMod q) := by
    rw [hcard, ZMod.isUnit_iff_coprime]
    exact fun h => hq h.symm
  obtain ⟨F₀, hF₀, x₀, hx₀⟩ := nonzero_additive_of_nonunit_order (Multiplicative A) (ZMod q) hu
  let F : A → Matrix (Fin 1) (Fin 1) ℤ := fun x =>
    (F₀ (Multiplicative.ofAdd x)).map fun z => ((z.val : ℕ) : ℤ)
  have hred : ∀ x, (F x).map (Int.cast : ℤ → ZMod q) = F₀ (Multiplicative.ofAdd x) := fun x => by
    ext i j
    simp [F]
  have hD : ∀ x y, (F (x + y) - F x - F y).map (Int.cast : ℤ → ZMod q) = 0 := fun x y => by
    rw [map_intCast_sub_sub, hred, hred, hred, ofAdd_add, hF₀, add_sub_cancel_left, sub_self]
  refine ⟨F, hD, fun C => ?_⟩
  simp only [hD, logImage_zero, sum_const_zero, mul_zero, hred]
  have hpos : 0 < ∑ a, logImage (F₀ (Multiplicative.ofAdd a)) :=
    lt_of_lt_of_le hx₀ (single_le_sum (f := fun a => logImage (F₀ (Multiplicative.ofAdd a)))
      (fun a _ => logImage_nonneg _) (mem_univ (Multiplicative.toAdd x₀)))
  have hA0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact mul_pos hA0 hpos

end P0030Images
