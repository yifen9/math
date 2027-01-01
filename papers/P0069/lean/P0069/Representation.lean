module

public import P0069.Theorems

public section

noncomputable section

namespace P0069

open B0189 B0189.TracialFunctional

variable {D : Type} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]

theorem leftRep_add (φ : TracialFunctional D) (a b : D) :
    φ.leftRep (a + b) = φ.leftRep a + φ.leftRep b :=
  φ.ext_coe fun c => by
    simp [leftRep_coe, add_mul, UniformSpace.Completion.coe_add]

theorem leftRep_smul (φ : TracialFunctional D) (c : ℂ) (a : D) :
    φ.leftRep (c • a) = c • φ.leftRep a :=
  φ.ext_coe fun b => by
    simp [leftRep_coe, UniformSpace.Completion.coe_smul]

def leftRepHom (φ : TracialFunctional D) : D →⋆ₐ[ℂ] (φ.GNS →L[ℂ] φ.GNS) where
  toFun := φ.leftRep
  map_one' := φ.leftRep_one
  map_mul' := φ.leftRep_mul
  map_zero' := by simpa using leftRep_smul φ 0 0
  map_add' := leftRep_add φ
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, leftRep_smul,
      φ.leftRep_one]
  map_star' := φ.leftRep_star

theorem cor_leftRep (φ : TracialFunctional D) :
    (∀ a b : D, φ.leftRep (a + b) = φ.leftRep a + φ.leftRep b) ∧
    (∀ (c : ℂ) (a : D), φ.leftRep (c • a) = c • φ.leftRep a) ∧
    ∃ π : D →⋆ₐ[ℂ] (φ.GNS →L[ℂ] φ.GNS), ∀ a, π a = φ.leftRep a :=
  ⟨leftRep_add φ, leftRep_smul φ, leftRepHom φ, fun _ => rfl⟩

end P0069
