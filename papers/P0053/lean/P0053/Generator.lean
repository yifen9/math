module

public import P0053.Theorems

@[expose] public section

namespace P0053

open Finset Real B0167

noncomputable section

variable {n s : ℕ}

def exchangeRate (A : Fin n → Fin s → ℝ) (w : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin s)
    (x y : Fin n) : ℝ :=
  w x y / (A x (σ x) * A y (σ y))

def exchangeGenerator (A : Fin n → Fin s → ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → Fin s) → ℝ) (σ : Fin n → Fin s) : ℝ :=
  ∑ x, ∑ y, if x < y then exchangeRate A w σ x y * (f (σ ∘ Equiv.swap x y) - f σ) else 0

theorem swap_comp_swap (σ : Fin n → Fin s) (x y : Fin n) :
    (σ ∘ Equiv.swap x y) ∘ Equiv.swap x y = σ := by
  funext z
  simp only [Function.comp_apply, Equiv.swap_apply_self]

theorem weight_comp_swap {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (σ : Fin n → Fin s) {x y : Fin n} (hxy : x ≠ y) :
    fieldLaw k A (σ ∘ Equiv.swap x y) /
        (A x ((σ ∘ Equiv.swap x y) x) * A y ((σ ∘ Equiv.swap x y) y)) =
      fieldLaw k A σ / (A x (σ x) * A y (σ y)) := by
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [div_eq_div_iff (mul_pos (hA x (σ y)) (hA y (σ x))).ne'
    (mul_pos (hA x (σ x)) (hA y (σ y))).ne']
  exact fieldLaw_comp_swap_mul σ hxy

theorem cor_detailed_balance {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (w : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin s) {x y : Fin n} (hxy : x ≠ y) :
    fieldLaw k A σ * exchangeRate A w σ x y =
      fieldLaw k A (σ ∘ Equiv.swap x y) * exchangeRate A w (σ ∘ Equiv.swap x y) x y := by
  have h := weight_comp_swap (k := k) hA σ hxy
  unfold exchangeRate
  rw [mul_div_assoc', mul_div_assoc', mul_comm (fieldLaw k A σ), mul_div_assoc,
    mul_comm (fieldLaw k A (σ ∘ Equiv.swap x y)), mul_div_assoc, h]

theorem sum_mul_sub_comp_swap (c f : (Fin n → Fin s) → ℝ) (x y : Fin n)
    (hc : ∀ σ, c (σ ∘ Equiv.swap x y) = c σ) :
    ∑ σ, c σ * f σ * (f σ - f (σ ∘ Equiv.swap x y)) =
      (∑ σ, c σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2) / 2 := by
  have h : ∑ σ, c σ * f σ * (f σ - f (σ ∘ Equiv.swap x y)) =
      ∑ σ, c σ * f (σ ∘ Equiv.swap x y) * (f (σ ∘ Equiv.swap x y) - f σ) := by
    refine (Equiv.sum_comp (compEquiv (Equiv.swap x y)) _).symm.trans
      (Finset.sum_congr rfl fun σ _ => ?_)
    show c (σ ∘ Equiv.swap x y) * f (σ ∘ Equiv.swap x y) *
        (f (σ ∘ Equiv.swap x y) - f ((σ ∘ Equiv.swap x y) ∘ Equiv.swap x y)) = _
    rw [hc, swap_comp_swap]
  have h2 : ∑ σ, c σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 =
      ∑ σ, c σ * f σ * (f σ - f (σ ∘ Equiv.swap x y)) +
        ∑ σ, c σ * f (σ ∘ Equiv.swap x y) * (f (σ ∘ Equiv.swap x y) - f σ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [h2, ← h]
  ring

theorem generator_pair {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (w : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → Fin s) → ℝ) (x y : Fin n) :
    ∑ σ, fieldLaw k A σ * f σ *
        (if x < y then exchangeRate A w σ x y * (f (σ ∘ Equiv.swap x y) - f σ) else 0) =
      -(if x < y then w x y *
        ((∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 /
          (A x (σ x) * A y (σ y))) / 2) else 0) := by
  by_cases hxy : x < y
  · simp only [ite_eq_left hxy]
    have h := sum_mul_sub_comp_swap (fun σ => fieldLaw k A σ / (A x (σ x) * A y (σ y))) f x y
      fun σ => weight_comp_swap hA σ (ne_of_lt hxy)
    have e1 : ∑ σ, fieldLaw k A σ * f σ *
        (exchangeRate A w σ x y * (f (σ ∘ Equiv.swap x y) - f σ)) =
        -w x y * ∑ σ, fieldLaw k A σ / (A x (σ x) * A y (σ y)) * f σ *
          (f σ - f (σ ∘ Equiv.swap x y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold exchangeRate
      ring
    have e2 : ∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 /
        (A x (σ x) * A y (σ y)) =
        ∑ σ, fieldLaw k A σ / (A x (σ x) * A y (σ y)) * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by ring
    rw [e1, e2]
    linear_combination (-w x y) * h
  · simp only [ite_eq_right hxy, mul_zero, Finset.sum_const_zero, neg_zero]

theorem cor_generator_form {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (w : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → Fin s) → ℝ) :
    -∑ σ, fieldLaw k A σ * f σ * exchangeGenerator A w f σ = fieldDirichletForm k A w f := by
  unfold exchangeGenerator fieldDirichletForm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [generator_pair hA, neg_neg]

end

end P0053
