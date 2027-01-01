module

public import P0066.Theorems
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section

namespace P0066

open B0182 Finset
open scoped BigOperators Classical

theorem hasRightInverse_castHom {a b r n : ℕ} (hab : a ∣ b) {y : Fin r → Fin n → ZMod b}
    (hy : HasRightInverse y) :
    HasRightInverse fun i j => ZMod.castHom hab (ZMod a) (y i j) := by
  obtain ⟨W, hW⟩ := hy
  refine ⟨fun j k => ZMod.castHom hab (ZMod a) (W j k), fun i k => ?_⟩
  have h := congrArg (ZMod.castHom hab (ZMod a)) (hW i k)
  rw [map_sum] at h
  simp only [map_mul] at h
  rw [h]
  split_ifs <;> simp only [map_one, map_zero]

theorem linearIndependent_of_hasRightInverse {p r n : ℕ} [Fact p.Prime]
    {y : Fin r → Fin n → ZMod p} (hy : HasRightInverse y) : LinearIndependent (ZMod p) y := by
  obtain ⟨W, hW⟩ := hy
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h1 : ∀ j, ∑ i, g i * y i j = 0 := fun j => by
    have := congrFun hg j
    simpa [Finset.sum_apply] using this
  calc g k = ∑ i, g i * (if i = k then 1 else 0) := by simp
    _ = ∑ i, g i * ∑ j, y i j * W j k := by simp only [hW]
    _ = ∑ j, (∑ i, g i * y i j) * W j k := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [h1]

theorem hasRightInverse_iff_prime_pow {p e r n : ℕ} [hp : Fact p.Prime] (he : 0 < e)
    (y : Fin r → Fin n → ZMod (p ^ e)) :
    HasRightInverse y ↔ LinearIndependent (ZMod p)
      (fun i j => ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) (y i j)) := by
  constructor
  · intro hy
    exact linearIndependent_of_hasRightInverse (hasRightInverse_castHom _ hy)
  · intro hli
    have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    exact hasRightInverse_of_hasLeftInverse
      (B0057.hasLeftInverse_of_linearIndependent rfl (dvd_pow_self p he.ne') hli)

theorem expect_linearIndependent {p r n : ℕ} [hp : Fact p.Prime] (hrn : r ≤ n) :
    𝔼 y : Fin r → Fin n → ZMod p, (if LinearIndependent (ZMod p) y then (1 : ℝ) else 0) =
      ∏ i : Fin r, (1 - (p : ℝ) ^ (((i : ℕ) : ℤ) - n)) := by
  classical
  have hcard := card_linearIndependent (K := ZMod p) (V := Fin n → ZMod p) (k := r)
    (by rw [Module.finrank_fin_fun]; exact hrn)
  rw [Module.finrank_fin_fun, ZMod.card] at hcard
  have hfilter : (#(univ.filter fun y : Fin r → Fin n → ZMod p =>
      LinearIndependent (ZMod p) y)) =
      Nat.card {s : Fin r → Fin n → ZMod p // LinearIndependent (ZMod p) s} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hden : (((p ^ n) ^ r : ℕ) : ℝ) = ∏ _i : Fin r, ((p : ℝ) ^ n) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [Fintype.expect_eq_sum_div_card, sum_boole, hfilter, hcard, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_prod, hden,
    ← Finset.prod_div_distrib]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine Finset.prod_congr rfl fun i _ => ?_
  have hle : p ^ (i : ℕ) ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos (by omega)
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, zpow_sub₀ hp0, zpow_natCast, zpow_natCast,
    sub_div, div_self (pow_ne_zero _ hp0)]

theorem expect_hasRightInverse_mul {a b r n : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) :
    𝔼 y : Fin r → Fin n → ZMod (a * b), (if HasRightInverse y then (1 : ℝ) else 0) =
      (𝔼 y : Fin r → Fin n → ZMod a, (if HasRightInverse y then (1 : ℝ) else 0)) *
        𝔼 y : Fin r → Fin n → ZMod b, (if HasRightInverse y then (1 : ℝ) else 0) := by
  classical
  set e := ZMod.chineseRemainder hab with he
  have hfst : ∀ x, (e x).1 = ZMod.castHom (dvd_mul_right a b) (ZMod a) x := fun x =>
    RingHom.congr_fun (Subsingleton.elim ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_right a b) (ZMod a))) x
  have hsnd : ∀ x, (e x).2 = ZMod.castHom (dvd_mul_left b a) (ZMod b) x := fun x =>
    RingHom.congr_fun (Subsingleton.elim ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_left b a) (ZMod b))) x
  let E : (Fin r → Fin n → ZMod (a * b)) ≃
      (Fin r → Fin n → ZMod a) × (Fin r → Fin n → ZMod b) :=
    { toFun := fun y => (fun i j => (e (y i j)).1, fun i j => (e (y i j)).2)
      invFun := fun z i j => e.symm (z.1 i j, z.2 i j)
      left_inv := fun y => by
        funext i j
        simp
      right_inv := fun z => by
        simp }
  have hiff : ∀ y, HasRightInverse y ↔ HasRightInverse (E y).1 ∧ HasRightInverse (E y).2 := by
    intro y
    have h1 : (E y).1 = fun i j => ZMod.castHom (dvd_mul_right a b) (ZMod a) (y i j) :=
      funext fun i => funext fun j => hfst _
    have h2 : (E y).2 = fun i j => ZMod.castHom (dvd_mul_left b a) (ZMod b) (y i j) :=
      funext fun i => funext fun j => hsnd _
    rw [h1, h2]
    exact ⟨fun hy => ⟨hasRightInverse_castHom _ hy, hasRightInverse_castHom _ hy⟩,
      fun h => hasRightInverse_of_coprime hab h.1 h.2⟩
  rw [Fintype.expect_equiv E _ (fun z => (if HasRightInverse z.1 then (1 : ℝ) else 0) *
      (if HasRightInverse z.2 then (1 : ℝ) else 0)) fun y => by
    by_cases h1 : HasRightInverse (E y).1 <;> by_cases h2 : HasRightInverse (E y).2
    · simp only [show HasRightInverse y from (hiff y).2 ⟨h1, h2⟩, h1, h2, ↓reduceIte, mul_one]
    · have h : ¬ HasRightInverse y := fun h => h2 ((hiff y).1 h).2
      simp only [h, h1, h2, ↓reduceIte, mul_zero]
    · have h : ¬ HasRightInverse y := fun h => h1 ((hiff y).1 h).1
      simp only [h, h1, h2, ↓reduceIte, zero_mul]
    · have h : ¬ HasRightInverse y := fun h => h1 ((hiff y).1 h).1
      simp only [h, h1, h2, ↓reduceIte, zero_mul]]
  rw [B0057.expect_prod_type, Fintype.expect_mul_expect]

theorem expect_hasRightInverse_prime_pow {p e r n : ℕ} [hp : Fact p.Prime] [NeZero (p ^ e)]
    (he : 0 < e) :
    𝔼 y : Fin r → Fin n → ZMod (p ^ e), (if HasRightInverse y then (1 : ℝ) else 0) =
      𝔼 y : Fin r → Fin n → ZMod p, (if LinearIndependent (ZMod p) y then (1 : ℝ) else 0) := by
  classical
  have hd : p ∣ p ^ e := dvd_pow_self p he.ne'
  let red : (Fin r → Fin n → ZMod (p ^ e)) →+ (Fin r → Fin n → ZMod p) :=
    AddMonoidHom.compLeft (AddMonoidHom.compLeft (ZMod.castHom hd (ZMod p)).toAddMonoidHom
      (Fin n)) (Fin r)
  have hred : Function.Surjective red := by
    intro z
    choose s hs using ZMod.castHom_surjective hd
    exact ⟨fun i j => s (z i j), funext fun i => funext fun j => hs _⟩
  rw [← B0182.expect_comp_surjective red hred]
  refine Finset.expect_congr rfl fun y _ => ?_
  rw [hasRightInverse_iff_prime_pow he y]
  rfl

theorem expect_hasRightInverse (m r n : ℕ) [NeZero m] (hrn : r ≤ n) :
    𝔼 y : Fin r → Fin n → ZMod m, (if HasRightInverse y then (1 : ℝ) else 0) =
      ∏ p ∈ m.primeFactors, ∏ i : Fin r, (1 - (p : ℝ) ^ (((i : ℕ) : ℤ) - n)) := by
  classical
  have key : ∀ m : ℕ, ∀ [NeZero m],
      𝔼 y : Fin r → Fin n → ZMod m, (if HasRightInverse y then (1 : ℝ) else 0) =
        ∏ p ∈ m.primeFactors, ∏ i : Fin r, (1 - (p : ℝ) ^ (((i : ℕ) : ℤ) - n)) := by
    intro m
    induction m using Nat.recOnPosPrimePosCoprime with
    | prime_pow p e hp he =>
      intro _
      have : Fact p.Prime := ⟨hp⟩
      rw [expect_hasRightInverse_prime_pow he, expect_linearIndependent hrn,
        Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton]
    | zero => intro h; exact absurd rfl h.out
    | one =>
      intro _
      have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
      have hall : ∀ y : Fin r → Fin n → ZMod 1, HasRightInverse y :=
        fun y => ⟨0, fun _ _ => Subsingleton.elim _ _⟩
      simp [hall]
    | coprime a b ha hb hab iha ihb =>
      intro _
      have : NeZero a := ⟨by omega⟩
      have : NeZero b := ⟨by omega⟩
      rw [expect_hasRightInverse_mul hab, iha, ihb, Nat.Coprime.primeFactors_mul hab,
        Finset.prod_union hab.disjoint_primeFactors]
  exact key m

end P0066
