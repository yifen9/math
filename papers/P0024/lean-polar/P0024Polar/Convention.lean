module

public import B0061.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace P0024Polar

open Finset Matrix B0061.Statements

section Convention

theorem kronPow_mul {R : Type*} [CommRing R] {d : ℕ} (A B : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    kronPow A k * kronPow B k = kronPow (A * B) k := by
  ext x z
  rw [Matrix.mul_apply]
  simp only [kronPow, of_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv finFunctionFinEquiv.symm _ _ fun y => prod_mul_distrib.symm).trans
    (Fintype.prod_sum _).symm

theorem kronPow_one {R : Type*} [CommRing R] {d : ℕ} (k : ℕ) :
    kronPow (1 : Matrix (Fin d) (Fin d) R) k = 1 := by
  ext x z
  simp only [kronPow, of_apply]
  by_cases h : x = z
  · subst h
    simp
  · rw [one_apply_ne h]
    have h' : finFunctionFinEquiv.symm x ≠ finFunctionFinEquiv.symm z :=
      fun e => h (finFunctionFinEquiv.symm.injective e)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h'
    exact prod_eq_zero (mem_univ l) (one_apply_ne hl)

def polarKernelT : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 1]

theorem polarKernelT_mul_self : polarKernelT * polarKernelT = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide

theorem cor_convention_inv (k : ℕ) : kronPow polarKernelT k * kronPow polarKernelT k = 1 := by
  rw [kronPow_mul, polarKernelT_mul_self, kronPow_one]

theorem sum_two_pow_add_one : ∀ k : ℕ, ∑ l : Fin k, 2 ^ (l : ℕ) + 1 = 2 ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have := sum_two_pow_add_one k
    rw [pow_succ]
    omega

theorem rev_finFunctionFinEquiv (k : ℕ) (f : Fin k → Fin 2) :
    Fin.rev (finFunctionFinEquiv f) = finFunctionFinEquiv (fun l => Fin.rev (f l)) := by
  apply Fin.ext
  rw [Fin.val_rev, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  have h1 : ∀ l : Fin k, ((Fin.rev (f l) : Fin 2) : ℕ) * 2 ^ (l : ℕ) +
      ((f l : Fin 2) : ℕ) * 2 ^ (l : ℕ) = 2 ^ (l : ℕ) := by
    intro l
    rw [Fin.val_rev, ← add_mul]
    have := (f l).isLt
    have e : 2 - ((f l : ℕ) + 1) + (f l : ℕ) = 1 := by omega
    rw [e, one_mul]
  have h2 : ∑ l : Fin k, ((Fin.rev (f l) : Fin 2) : ℕ) * 2 ^ (l : ℕ) +
      ∑ l : Fin k, ((f l : Fin 2) : ℕ) * 2 ^ (l : ℕ) = ∑ l : Fin k, 2 ^ (l : ℕ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => h1 l
  have h3 := sum_two_pow_add_one k
  set a := ∑ l : Fin k, ((Fin.rev (f l) : Fin 2) : ℕ) * 2 ^ (l : ℕ)
  set b := ∑ l : Fin k, ((f l : Fin 2) : ℕ) * 2 ^ (l : ℕ)
  set c := ∑ l : Fin k, 2 ^ (l : ℕ)
  set P := 2 ^ k
  omega

theorem finFunctionFinEquiv_symm_rev (k : ℕ) (x : Fin (2 ^ k)) :
    finFunctionFinEquiv.symm (Fin.rev x) = fun l => Fin.rev (finFunctionFinEquiv.symm x l) := by
  rw [Equiv.symm_apply_eq, ← rev_finFunctionFinEquiv, Equiv.apply_symm_apply]

def revMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if j = Fin.rev i then 1 else 0

theorem revMatrix_mul_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    revMatrix n * M * revMatrix n = M.submatrix Fin.rev Fin.rev := by
  ext x z
  rw [Matrix.mul_apply]
  have e : ∀ w : Fin n, (z = Fin.rev w) ↔ (w = Fin.rev z) := fun w => by
    constructor
    · rintro rfl
      rw [Fin.rev_rev]
    · rintro rfl
      rw [Fin.rev_rev]
  simp only [Matrix.mul_apply, revMatrix, of_apply, submatrix_apply, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, e]

theorem cor_convention_transpose (k : ℕ) :
    (kronPow polarKernelT k)ᵀ = revMatrix (2 ^ k) * kronPow polarKernelT k * revMatrix (2 ^ k) := by
  rw [revMatrix_mul_mul]
  ext x z
  simp only [transpose_apply, submatrix_apply, kronPow, of_apply, finFunctionFinEquiv_symm_rev]
  refine prod_congr rfl fun l _ => ?_
  generalize finFunctionFinEquiv.symm x l = i
  generalize finFunctionFinEquiv.symm z l = j
  fin_cases i <;> fin_cases j <;> rfl

end Convention

end P0024Polar
