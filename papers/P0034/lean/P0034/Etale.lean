module

public import P0034.Theorems
public import Mathlib.RingTheory.Etale.Field

public section

namespace P0034

universe u

open B0081 IntermediateField MulAction

section Fibers

variable {Γ : Type*} [Group Γ] {S : Type*} [MulAction Γ S]

instance fiberMulAction (ω : Quotient (orbitRel Γ S)) :
    MulAction Γ {x : S // Quotient.mk (orbitRel Γ S) x = ω} where
  smul g x := ⟨g • x.1, (@Quotient.sound _ (orbitRel Γ S) _ _ (mem_orbit x.1 g)).trans x.2⟩
  one_smul x := Subtype.ext (one_smul Γ x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

theorem stabilizer_fiber_out (ω : Quotient (orbitRel Γ S)) :
    stabilizer Γ (⟨ω.out, Quotient.out_eq ω⟩ : {x : S // Quotient.mk (orbitRel Γ S) x = ω}) =
      stabilizer Γ ω.out := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  exact Subtype.ext_iff

theorem exists_smul_fiber_out (ω : Quotient (orbitRel Γ S))
    (t : {x : S // Quotient.mk (orbitRel Γ S) x = ω}) :
    ∃ g : Γ, g • (⟨ω.out, Quotient.out_eq ω⟩ : {x : S // Quotient.mk (orbitRel Γ S) x = ω}) =
      t := by
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (Quotient.exact (t.2.trans (Quotient.out_eq ω).symm))
  exact ⟨g, Subtype.ext hg⟩

end Fibers

section Algebras

variable (k D : Type u) [Field k] [Field D] [Algebra k D]

noncomputable def equivariantMapsSigmaEquiv {ι : Type u} (F : ι → Type u)
    [∀ i, MulAction (D ≃ₐ[k] D) (F i)] :
    equivariantMaps k D (Σ i, F i) ≃ₐ[k] Π i, equivariantMaps k D (F i) where
  toFun f i := ⟨fun x ↦ f.1 ⟨i, x⟩, fun g x ↦ f.2 g ⟨i, x⟩⟩
  invFun f := ⟨fun p ↦ (f p.1).1 p.2, fun g p ↦ (f p.1).2 g p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def equivariantMapsOrbitEquiv (S : Type u) [MulAction (D ≃ₐ[k] D) S] :
    equivariantMaps k D S ≃ₐ[k]
      Π ω : Quotient (orbitRel (D ≃ₐ[k] D) S), fixedField (stabilizer (D ≃ₐ[k] D) ω.out) :=
  (equivariantMapsCongr k D _ S (Equiv.sigmaFiberEquiv (Quotient.mk (orbitRel (D ≃ₐ[k] D) S)))
      (fun _ _ ↦ rfl)).symm.trans
    ((equivariantMapsSigmaEquiv k D _).trans (AlgEquiv.piCongrRight fun ω ↦
      (equivariantMapsTransitiveEquiv k D _ _ (exists_smul_fiber_out ω)).trans
        (equivOfEq (congrArg fixedField (stabilizer_fiber_out ω)))))

theorem cor_equivariantMaps_equiv_pi (S : Type u) [MulAction (D ≃ₐ[k] D) S] :
    Nonempty (equivariantMaps k D S ≃ₐ[k]
      Π ω : Quotient (orbitRel (D ≃ₐ[k] D) S), fixedField (stabilizer (D ≃ₐ[k] D) ω.out)) :=
  ⟨equivariantMapsOrbitEquiv k D S⟩

theorem cor_etale_equivariantMaps [FiniteDimensional k D] [IsGalois k D] (S : Type u)
    [MulAction (D ≃ₐ[k] D) S] [Finite S] : Algebra.Etale k (equivariantMaps k D S) :=
  (Algebra.Etale.iff_exists_algEquiv_prod _ _).mpr
    ⟨Quotient (orbitRel (D ≃ₐ[k] D) S), inferInstance,
      fun ω ↦ fixedField (stabilizer (D ≃ₐ[k] D) ω.out), fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, equivariantMapsOrbitEquiv k D S,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

end Algebras

end P0034
