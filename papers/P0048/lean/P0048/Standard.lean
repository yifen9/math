module

public import P0048.Theorems

@[expose] public section

namespace P0048

open Module Finset LinearMap B0139

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

theorem subspaceDistance_eq_zero_iff (A B : Submodule ℂ V) :
    subspaceDistance A B = 0 ↔ A = B := by
  constructor
  · intro hd
    have h1 : finrank ℂ ↥(A ⊓ B) ≤ finrank ℂ A := Submodule.finrank_mono inf_le_left
    have h2 : finrank ℂ ↥(A ⊓ B) ≤ finrank ℂ B := Submodule.finrank_mono inf_le_right
    have h1' : (finrank ℂ ↥(A ⊓ B) : ℝ) ≤ finrank ℂ A := by exact_mod_cast h1
    have h2' : (finrank ℂ ↥(A ⊓ B) : ℝ) ≤ finrank ℂ B := by exact_mod_cast h2
    rw [subspaceDistance] at hd
    have e1 : (finrank ℂ ↥(A ⊓ B) : ℝ) = finrank ℂ A := by linarith
    have e2 : (finrank ℂ ↥(A ⊓ B) : ℝ) = finrank ℂ B := by linarith
    have hA : A ⊓ B = A :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by exact_mod_cast e1)
    have hB : A ⊓ B = B :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by exact_mod_cast e2)
    exact hA.symm.trans hB
  · rintro rfl
    rw [subspaceDistance, inf_idem]
    ring

theorem IsCommutantProjection.trace_eq {U : Fin h → V ≃ₗᵢ[ℂ] V} {T Z : V →ₗ[ℂ] V}
    (hZ : IsCommutantProjection U T Z) :
    hilbertSchmidtInner LinearMap.id Z = hilbertSchmidtInner LinearMap.id T := by
  have h0 := hZ.orthogonal LinearMap.id (isCommuting_id U)
  rw [hilbertSchmidtInner_sub_right, sub_eq_zero] at h0
  exact h0.symm

end P0048
