module

public import P0052.Theorems

@[expose] public section

namespace P0052

open B0163.Statements Matrix Module

variable {k : Type*} [Field k] {d : ℕ}

noncomputable def endHomToGL {G : Type*} [Group G] (ρ : G →* Module.End k (Fin d → k)) :
    G →* GL (Fin d) k :=
  B0163.linearEquivToGL.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin d → k)).toMonoidHom.comp
      ρ.toHomUnits)

theorem rank_sub_endHomToGL {G : Type*} [Group G] (ρ : G →* Module.End k (Fin d → k))
    (A : Matrix (Fin d) (Fin d) k) (x : G) :
    (A - (endHomToGL ρ x : Matrix (Fin d) (Fin d) k)).rank =
      finrank k (LinearMap.range (ρ x - A.mulVecLin)) := by
  rw [endHomToGL, MonoidHom.comp_apply, B0163.rank_sub_linearEquivToGL]
  rfl

theorem linearRankStable_mono {Γ : Type*} [Group Γ] {C C' : ℕ} (hC : C ≤ C')
    (h : LinearRankStable k Γ C) : LinearRankStable k Γ C' := fun d r f hf =>
  (h d r f hf).imp fun _ hρ x => (hρ x).trans (Nat.mul_le_mul_right r hC)

theorem linearRankStable_of_add_int {C : ℕ} (h : AddLinearRankStable k ℤ C) :
    LinearRankStable k (Multiplicative ℤ) C := fun d r f hf =>
  h d r (fun x => f (Multiplicative.ofAdd x)) hf

end P0052
