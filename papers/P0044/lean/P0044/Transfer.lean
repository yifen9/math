module

public import P0044.Theorems
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

namespace P0044

open B0107

theorem decodable_comp {k : ℕ} {M A B : Type*} [AddCommGroup M] {E : Message k M → A}
    (hE : Decodable E) (f : A → B) (g : B → A) (hgf : ∀ a, g (f a) = a) :
    Decodable (f ∘ E) := by
  obtain ⟨D, hD⟩ := hE
  exact ⟨fun y s e => D y s (g e), fun y z => by
    simp only [Function.comp_apply, hgf]
    exact hD y z⟩

def sideInformationMap (F : Type*) [Field F] {k b : ℕ} (y : Point k) :
    Message k (Fin b → F) →ₗ[F] (Point k → Coordinate k → Coordinate k → Fin b → F) where
  toFun := sideInformation y
  map_add' z w := by
    funext x i j
    simp only [sideInformation, Pi.add_apply]
    split_ifs <;> abel
  map_smul' a z := by
    funext x i j
    simp only [sideInformation, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> first | rfl | exact (smul_sub a _ _).symm | exact (smul_zero a).symm

theorem decodable_iff_linear_decoder (F : Type*) [Field F] (k b l : ℕ)
    (E : Message k (Fin b → F) →ₗ[F] (Fin l → F)) :
    Decodable ⇑E ↔ ∀ y : Point k, ∃ D : ((Point k → Coordinate k → Coordinate k → Fin b → F) ×
      (Fin l → F)) →ₗ[F] (Fin b → F), ∀ z, D (sideInformation y z, E z) = z y 0 := by
  constructor
  · rintro ⟨D, hD⟩ y
    let φ := (sideInformationMap F (b := b) y).prod E
    let π : Message k (Fin b → F) →ₗ[F] (Fin b → F) :=
      { toFun := fun z => z y 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker φ ≤ LinearMap.ker π := by
      intro z hz
      rw [LinearMap.mem_ker] at hz ⊢
      have h1 : sideInformation y z = 0 := congrArg Prod.fst hz
      have h2 : E z = 0 := congrArg Prod.snd hz
      have h0 : sideInformation y (0 : Message k (Fin b → F)) = 0 :=
        map_zero (sideInformationMap F (b := b) y)
      have hz' := hD y z
      have hz0 := hD y 0
      rw [h1, h2] at hz'
      rw [h0, map_zero] at hz0
      change z y 0 = 0
      exact hz'.symm.trans hz0
    obtain ⟨g, hg⟩ := LinearMap.exists_extend
      ((LinearMap.ker φ).liftQ π hker ∘ₗ φ.quotKerEquivRange.symm.toLinearMap)
    refine ⟨g, fun z => ?_⟩
    have h := LinearMap.congr_fun hg ⟨φ z, LinearMap.mem_range_self φ z⟩
    have e : φ.quotKerEquivRange.symm ⟨φ z, LinearMap.mem_range_self φ z⟩ =
        (LinearMap.ker φ).mkQ z :=
      LinearMap.quotKerEquivRange_symm_apply_image φ z _
    change g (φ z) = (LinearMap.ker φ).liftQ π hker
      (φ.quotKerEquivRange.symm ⟨φ z, LinearMap.mem_range_self φ z⟩) at h
    rw [e] at h
    exact h
  · intro h
    choose D hD using h
    exact ⟨fun y s e => D y (s, e), hD⟩

end P0044
