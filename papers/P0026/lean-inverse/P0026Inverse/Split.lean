module

public import P0026Inverse.Theorems

@[expose] public section

namespace P0026Inverse

open Finset B0056 B0069
open scoped BigOperators

variable {X : Type*} [AddCommGroup X]

theorem sum_cube_succ {M : Type*} [AddCommMonoid M] {s : ℕ} (φ : (Fin (s + 1) → Bool) → M) :
    ∑ ω, φ ω = ∑ ω, φ (Fin.cons false ω) + ∑ ω, φ (Fin.cons true ω) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => φ (Fin.cons p.1 p.2)) φ
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

theorem sum_ite_cons {s : ℕ} (e : Bool) (ω : Fin s → Bool) (a : X) (h : Fin s → X) :
    (∑ i, if (Fin.cons e ω : Fin (s + 1) → Bool) i then (Fin.cons a h : Fin (s + 1) → X) i
      else 0) = (if e then a else 0) + ∑ i, if ω i then h i else 0 :=
  cubeSum_cons e ω a h

theorem sum_sign_cons {s : ℕ} (P : X → UnitAddCircle) (x k : X) (h : Fin s → X) :
    ∑ ω : Fin (s + 1) → Bool, (-1 : ℤ) ^ #{i | ω i} •
        P (x + ∑ i, if ω i then (Fin.cons k h : Fin (s + 1) → X) i else 0) =
      ∑ ω : Fin s → Bool, (-1 : ℤ) ^ #{i | ω i} • P (x + ∑ i, if ω i then h i else 0) -
        ∑ ω : Fin s → Bool, (-1 : ℤ) ^ #{i | ω i} • P (x + k + ∑ i, if ω i then h i else 0) := by
  rw [sum_cube_succ]
  simp only [card_cons_filter, sum_ite_cons, Bool.false_eq_true, ↓reduceIte, zero_add, pow_add,
    pow_one, neg_one_mul, neg_smul, Finset.sum_neg_distrib, add_assoc]
  rw [sub_eq_add_neg]

theorem isPolynomial_sub_shift {d : ℕ} {P : X → UnitAddCircle}
    (hP : IsPolynomialOfDegreeAtMost (d + 1) P) (k : X) :
    IsPolynomialOfDegreeAtMost d (fun x => P (x + k) - P x) := by
  intro x h
  have H := hP x (Fin.cons k h)
  rw [sum_sign_cons, sub_eq_zero] at H
  have e : ∀ y : X, x + y + k = x + k + y := fun y => add_right_comm x y k
  simp only [smul_sub, Finset.sum_sub_distrib, e]
  rw [sub_eq_zero]
  exact H.symm

theorem nsmul_pow_shift_eq_zero (m : ℕ) (k : X) (hk : m • k = 0) :
    ∀ (d : ℕ) (P : X → UnitAddCircle), IsPolynomialOfDegreeAtMost d P →
      ∀ x, (m ^ d) • (P (x + k) - P x) = 0 := by
  intro d
  induction d with
  | zero =>
    intro P hP x
    have H := hP x (Fin.cons k fun i => i.elim0)
    rw [sum_sign_cons] at H
    simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
      Finset.sum_empty, pow_zero, one_smul, add_zero] at H
    rw [pow_zero, one_smul, sub_eq_zero]
    rw [sub_eq_zero] at H
    exact H.symm
  | succ d ih =>
    intro P hP x
    have hQ := isPolynomial_sub_shift hP k
    have h1 : ∀ y, (m ^ d) • (P (y + k + k) - P (y + k)) = (m ^ d) • (P (y + k) - P y) := by
      intro y
      have h : (m ^ d) • ((P (y + k + k) - P (y + k)) - (P (y + k) - P y)) = 0 := ih _ hQ y
      rw [smul_sub, sub_eq_zero] at h
      exact h
    have h2 : ∀ j : ℕ, (m ^ d) • (P (x + j • k + k) - P (x + j • k)) =
        (m ^ d) • (P (x + k) - P x) := by
      intro j
      induction j with
      | zero => simp only [zero_nsmul, add_zero]
      | succ j ihj => rw [succ_nsmul, ← add_assoc, h1 (x + j • k), ihj]
    have h3 := Finset.sum_range_sub (fun j : ℕ => P (x + j • k)) m
    simp only [succ_nsmul, ← add_assoc, zero_nsmul, add_zero, hk, sub_self] at h3
    have h4 : (m ^ (d + 1)) • (P (x + k) - P x) =
        ∑ j ∈ range m, (m ^ d) • (P (x + j • k + k) - P (x + j • k)) := by
      rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_const, Finset.card_range,
        ← mul_nsmul', ← pow_succ']
    rw [h4, ← Finset.smul_sum, h3, nsmul_zero]

theorem cross_eq {d : ℕ} {P : X → UnitAddCircle} (hP : IsPolynomialOfDegreeAtMost d P) {p q : ℕ}
    (hpq : Nat.Coprime p q) {y z : X} (hy : p • y = 0) (hz : q • z = 0) (w : X) :
    P (w + y + z) = P (w + y) + P (w + z) - P w := by
  have h1 : (p ^ d) • (P (w + y + z) - P (w + y) - P (w + z) + P w) = 0 := by
    have e : P (w + y + z) - P (w + y) - P (w + z) + P w =
        (P (w + z + y) - P (w + z)) - (P (w + y) - P w) := by
      rw [add_right_comm w y z]
      abel
    rw [e, smul_sub, nsmul_pow_shift_eq_zero p y hy d P hP (w + z),
      nsmul_pow_shift_eq_zero p y hy d P hP w, sub_zero]
  have h2 : (q ^ d) • (P (w + y + z) - P (w + y) - P (w + z) + P w) = 0 := by
    have e : P (w + y + z) - P (w + y) - P (w + z) + P w =
        (P (w + y + z) - P (w + y)) - (P (w + z) - P w) := by
      abel
    rw [e, smul_sub, nsmul_pow_shift_eq_zero q z hz d P hP (w + y),
      nsmul_pow_shift_eq_zero q z hz d P hP w, sub_zero]
  have h3 := eq_zero_of_nsmul_eq_zero_of_coprime (p ^ d) (q ^ d) (Nat.Coprime.pow d d hpq) _ h1 h2
  rw [← sub_eq_zero, ← h3]
  abel

theorem cor_split {n : ℕ} {A : Fin n → Type*} [∀ i, AddCommGroup (A i)] (m : Fin n → ℕ)
    (hm : Pairwise fun i j => Nat.Coprime (m i) (m j)) (hA : ∀ i, ∀ a : A i, m i • a = 0)
    {d : ℕ} {P : (∀ i, A i) → UnitAddCircle} (hP : IsPolynomialOfDegreeAtMost d P)
    (x : ∀ i, A i) : P x = P 0 + ∑ i, (P (Pi.single i (x i)) - P 0) := by
  have hsingle : ∀ i, m i • (Pi.single i (x i) : ∀ i, A i) = 0 := by
    intro i
    funext j
    by_cases h : j = i
    · subst h
      simp [hA]
    · simp [h]
  have key : ∀ S : Finset (Fin n), P (∑ i ∈ S, Pi.single i (x i)) =
      P 0 + ∑ i ∈ S, (P (Pi.single i (x i)) - P 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, add_zero]
    | @insert j S hj ih =>
      have hz : (∏ i ∈ S, m i) • (∑ i ∈ S, Pi.single i (x i) : ∀ i, A i) = 0 := by
        rw [Finset.smul_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [← Finset.mul_prod_erase S m hi, mul_nsmul, hsingle i, nsmul_zero]
      have hcop : Nat.Coprime (m j) (∏ i ∈ S, m i) :=
        Nat.coprime_prod_right_iff.2 fun i hi => hm (ne_of_mem_of_not_mem hi hj).symm
      have hc := cross_eq hP hcop (hsingle j) hz 0
      rw [zero_add, zero_add] at hc
      rw [Finset.sum_insert hj, Finset.sum_insert hj, hc, ih]
      abel
  have h := key Finset.univ
  rwa [Finset.univ_sum_single] at h

end P0026Inverse
