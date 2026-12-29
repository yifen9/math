module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

theorem sum_eigenvalues_marginal_compl (Λ : Type) [Fintype Λ] [DecidableEq Λ] (X : Λ → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ψ : Cfg X → ℂ) (S : Finset Λ)
    (hA : (marginal X S (vecMulVec ψ (star ψ))).IsHermitian)
    (hB : (marginal X Sᶜ (vecMulVec ψ (star ψ))).IsHermitian) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ k, f (hA.eigenvalues k) = ∑ k, f (hB.eigenvalues k) := by
  have h1 := marginal_vecMulVec_eq X S ψ
  have h2 := marginal_compl_vecMulVec_eq X S ψ
  have h₁ := (posSemidef_self_mul_conjTranspose (pureFactor X S ψ)).1
  have h₂ := (posSemidef_conjTranspose_mul_self (pureFactor X S ψ)).1
  have h₃ := isHermitian_map_conj h₂
  rw [sum_eigenvalues_eq_re_trace hA f, sum_eigenvalues_eq_re_trace hB f,
    cfc_congr_matrix h1 hA h₁ f, cfc_congr_matrix h2 hB h₃ f, cfc_map_conj h₂ h₃ f,
    re_trace_map_conj, ← sum_eigenvalues_eq_re_trace h₁ f, ← sum_eigenvalues_eq_re_trace h₂ f]
  exact sum_eigenvalues_mul_conjTranspose _ h₁ h₂ hf

theorem card_eigenvalues_marginal_compl (Λ : Type) [Fintype Λ] [DecidableEq Λ] (X : Λ → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ψ : Cfg X → ℂ) (S : Finset Λ)
    (hA : (marginal X S (vecMulVec ψ (star ψ))).IsHermitian)
    (hB : (marginal X Sᶜ (vecMulVec ψ (star ψ))).IsHermitian) (t : ℝ) (ht : t ≠ 0) :
    (Finset.univ.filter fun k => hA.eigenvalues k = t).card =
      (Finset.univ.filter fun k => hB.eigenvalues k = t).card := by
  have h := sum_eigenvalues_marginal_compl Λ X ψ S hA hB
    (f := fun x => if x = t then (1 : ℝ) else 0) (ite_eq_right (Ne.symm ht))
  simp only [Finset.sum_boole] at h
  exact_mod_cast h

end P0009Marginal
