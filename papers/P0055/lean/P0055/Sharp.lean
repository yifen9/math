module

public import P0055.Theorems

public section

namespace P0055

open Finset B0055.Statements

theorem not_symmetrisedProductsBound_of_eq_zero (n : ℕ) (f : ℕ → ℕ) (hf : f 1 = 0) :
    ¬ B0169.Statements.SymmetrisedProductsBound (n + 2) f := by
  intro hS
  let T : (Fin (n + 2) → ZMod 2) →ₘₗ[ZMod 2] ZMod 2 :=
    MultilinearMap.mkPiAlgebra (ZMod 2) (Fin (n + 2)) (ZMod 2)
  have hTs : ∀ (σ : Equiv.Perm (Fin (n + 2))) (h : Fin (n + 2) → ZMod 2), T (h ∘ σ) = T h := by
    intro σ h
    simp only [T, MultilinearMap.mkPiAlgebra_apply, Function.comp_apply]
    exact Equiv.prod_comp σ h
  let A : Fin 1 → Finset (Fin (n + 2)) := fun _ => {0}
  have hT : ∃ s ≤ 1, PartitionRankLE (⇑T) s := by
    refine ⟨1, le_rfl, A, fun j => MultilinearMap.mkPiAlgebra (ZMod 2) (A j) (ZMod 2),
      fun j => MultilinearMap.mkPiAlgebra (ZMod 2) (((A j)ᶜ : Finset (Fin (n + 2)))) (ZMod 2),
      fun _ => ⟨singleton_nonempty 0, ⟨Fin.last (n + 1), by simp [A, Fin.ext_iff]⟩⟩, fun h => ?_⟩
    simp only [T, A, MultilinearMap.mkPiAlgebra_apply, Fin.sum_univ_one]
    rw [prod_coe_sort ({0} : Finset (Fin (n + 2))) h, prod_coe_sort ({0}ᶜ : Finset (Fin (n + 2))) h,
      prod_mul_prod_compl]
  obtain ⟨m, M, ℓ, k, S, c, hb, -, -, heq⟩ := hS 2 (ZMod 2) T 1 hTs hT
  have hm : m = 0 := by omega
  have hM : M = 0 := by omega
  subst hm hM
  have h1 := heq (fun _ => 1) (fun _ t => t.elim0)
  have h0 : ∀ μ : Fin 0 → ℕ, symProd S μ (fun _ : Fin (n + 2) => (1 : ZMod 2)) = 0 := by
    intro μ
    unfold symProd
    refine sum_eq_zero fun P _ => sum_eq_zero fun l _ => ?_
    obtain ⟨B, hB⟩ := P.parts_nonempty univ_nonempty.ne_empty
    exact (l ⟨B, hB⟩).elim0
  simp only [h0, mul_zero, sum_const_zero, T, MultilinearMap.mkPiAlgebra_apply,
    prod_const_one] at h1
  exact absurd h1 (by decide)

theorem symmetrisedProductsBound_sharp (e : ℕ) (he : e = 2 ∨ e = 3) (f : ℕ → ℕ) (hf : f 1 = 0) :
    ¬ B0169.Statements.SymmetrisedProductsBound e f := by
  rcases he with rfl | rfl
  · exact not_symmetrisedProductsBound_of_eq_zero 0 f hf
  · exact not_symmetrisedProductsBound_of_eq_zero 1 f hf

end P0055
