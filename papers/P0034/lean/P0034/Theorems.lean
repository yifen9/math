module

public import B0081

public section

namespace P0034

universe u

open B0081 Polynomial

theorem thm_monic_relation : Statements.MonicRelation.{u} := R0182

theorem thm_rational_local : Statements.RationalAndLocalEquivalence.{u} := R0183

theorem thm_uniform (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D]
    [IsGalois k D] :
    ∃ Δ : ℤ[X], Δ.Monic ∧ ∀ y ∈ integralDifferences (D ≃ₐ[k] D),
      aeval (lefschetzClass k) Δ * realization k D y = 0 ∧
        ∀ d, algebraMap _ (LocalizedGrothendieckRing k) (realization k D y) ∈
          dimensionFiltration k d :=
  exists_monic_forall_integralDifferences k D

end P0034
