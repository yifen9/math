module

public import B0014.Defs
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace P0004

open B0014.Statements

def coord {p n : ℕ} (x : Point n) (i : Fin n) : ZMod p := if x i then 1 else 0

def mobiusCoeff {p n : ℕ} (f : Point n → ZMod p) (A : Finset (Fin n)) : ZMod p :=
  ∑ τ ∈ A.powerset, (-1) ^ (A.card - τ.card) * f (pointOf τ)

def mobiusDegree {p n : ℕ} (f : Point n → ZMod p) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter fun A => mobiusCoeff f A ≠ 0).sup Finset.card

def signProd (p n : ℕ) : Point n → ZMod p := fun x => ∏ i, (1 - 2 * coord x i)

theorem coord_pointOf {p n : ℕ} (τ : Finset (Fin n)) (i : Fin n) :
    coord (p := p) (pointOf τ) i = if i ∈ τ then 1 else 0 := by
  unfold coord pointOf
  by_cases hi : i ∈ τ <;> simp [hi]

theorem signProd_pointOf (p n : ℕ) (τ : Finset (Fin n)) :
    signProd p n (pointOf τ) = (-1) ^ τ.card := by
  have h : ∀ i, (1 - 2 * coord (p := p) (pointOf τ) i) = if i ∈ τ then -1 else 1 := by
    intro i
    rw [coord_pointOf]
    split_ifs <;> ring
  unfold signProd
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

theorem signProd_expand (p n : ℕ) (x : Point n) :
    signProd p n x = ∑ A : Finset (Fin n), (-2 : ZMod p) ^ A.card * ∏ i ∈ A, coord x i := by
  unfold signProd
  have h : ∀ i, (1 - 2 * coord (p := p) x i) = -2 * coord x i + 1 := fun i => by ring
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]

theorem mobiusCoeff_signProd_univ (p n : ℕ) :
    mobiusCoeff (signProd p n) Finset.univ = 2 ^ n * (-1) ^ n := by
  unfold mobiusCoeff
  have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hc]
  have h : ∀ τ ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ZMod p) ^ (n - τ.card) * signProd p n (pointOf τ) = (-1) ^ n := by
    intro τ _
    rw [signProd_pointOf, ← pow_add, Nat.sub_add_cancel]
    simpa using Finset.card_le_univ τ
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_powerset, hc, nsmul_eq_mul]
  norm_cast

theorem odd_char_counterexample (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    (∀ (i : Fin n) (x : Point n), (1 - 2 * coord (p := p) x i) ≠ 0) ∧
    (∀ (i : Fin n) (x : Point n), 1 - (1 - 2 * coord (p := p) x i) ^ (p - 1) = 0) ∧
    (∀ x : Point n, signProd p n x =
      ∑ A : Finset (Fin n), (-2 : ZMod p) ^ A.card * ∏ i ∈ A, coord x i) ∧
    (-2 : ZMod p) ^ n ≠ 0 ∧
    mobiusDegree (signProd p n) = n ∧
    (1 ≤ n → ∃ x y : Point n, signProd p n x ≠ signProd p n y) := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hne : ∀ (i : Fin n) (x : Point n), (1 - 2 * coord (p := p) x i) ≠ 0 := by
    intro i x
    unfold coord
    split_ifs <;> norm_num
  have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hcoef : mobiusCoeff (signProd p n) Finset.univ ≠ 0 := by
    rw [mobiusCoeff_signProd_univ]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hm1)
  refine ⟨hne, fun i x => ?_, signProd_expand p n, pow_ne_zero _ (neg_ne_zero.2 h2), ?_, ?_⟩
  · rw [ZMod.pow_card_sub_one_eq_one (hne i x), sub_self]
  · unfold mobiusDegree
    apply le_antisymm
    · exact Finset.sup_le fun A _ => by simpa using Finset.card_le_univ A
    · have hmem : (Finset.univ : Finset (Fin n)) ∈
          (Finset.univ : Finset (Finset (Fin n))).filter
            fun A => mobiusCoeff (signProd p n) A ≠ 0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hcoef⟩
      simpa using Finset.le_sup (f := Finset.card) hmem
  · intro hn
    refine ⟨pointOf ∅, pointOf {⟨0, by omega⟩}, ?_⟩
    rw [signProd_pointOf, signProd_pointOf, Finset.card_empty, Finset.card_singleton, pow_zero,
      pow_one]
    intro h
    apply h2
    linear_combination h

end P0004
