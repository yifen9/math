import P0006.Cones

namespace P0006

open Finset

def atomOn {N : Type} [DecidableEq N] (i : N) : Finset N → ℝ := fun s => if i ∈ s then 1 else 0

def dropOn {N : Type} [Fintype N] [DecidableEq N] (i : N) : (Finset N → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj univ : (Finset N → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (univ.erase i)

def IsBalanced {N : Type} [DecidableEq N] (f : (Finset N → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ i, f (atomOn i) = 0

def balancedForm {N : Type} [Fintype N] [DecidableEq N] (f : (Finset N → ℝ) →ₗ[ℝ] ℝ) :
    (Finset N → ℝ) →ₗ[ℝ] ℝ :=
  f - ∑ i, f (atomOn i) • dropOn i

theorem dropOn_atomOn {N : Type} [Fintype N] [DecidableEq N] (i j : N) :
    dropOn j (atomOn i) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [dropOn, atomOn, h]

theorem isBalanced_balancedForm {N : Type} [Fintype N] [DecidableEq N]
    (f : (Finset N → ℝ) →ₗ[ℝ] ℝ) : IsBalanced (balancedForm f) := fun i => by
  simp [balancedForm, dropOn_atomOn, mul_ite]

theorem IsBalanced.shift {N : Type} [Fintype N] [DecidableEq N] {f : (Finset N → ℝ) →ₗ[ℝ] ℝ}
    (hf : IsBalanced f) (v : Finset N → ℝ) (μ : N → ℝ) :
    f (v - ∑ i, μ i • atomOn i) = f v := by
  have zero : ∀ i, f (atomOn i) = 0 := hf
  simp [zero]

end P0006
