module

public import P0065.Free
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

public section

noncomputable section

namespace P0065

open B0176 B0183 IsLocalRing ValuativeRel

universe u v w

theorem cor_local_field (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
    [CharP (ResidueField 𝒪[K]) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G) (X : Type w)
    (b : FreeProPBasis p G X) :
    IsSylvesterDomain (completedGroupAlgebra G 𝒪[K]) ∧ ∀ {a c : ℕ},
      (∀ D : Mat (completedGroupAlgebra G 𝒪[K]) a c,
        QuotientRankLimit (D.map (toLocalization G 𝒪[K])) (innerRank D) ∧
        QuotientRankBound (D.map (toLocalization G 𝒪[K])) (innerRank D)) ∧
      ∀ A : Mat (LocalizedGroupAlgebra G 𝒪[K]) a c,
        QuotientRankLimit A (innerRank A) ∧ QuotientRankBound A (innerRank A) :=
  ⟨(thm_R0472.{u, v, w}).2.2.2 p 𝒪[K] G hG X b,
    fun {_ _} => (thm_R0472.{u, v, w}).2.2.1 p 𝒪[K] G hG X b⟩

theorem cor_padic_integers (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G) (X : Type w)
    (b : FreeProPBasis p G X) :
    IsSylvesterDomain (completedGroupAlgebra G ℤ_[p]) ∧ ∀ {a c : ℕ},
      (∀ D : Mat (completedGroupAlgebra G ℤ_[p]) a c,
        QuotientRankLimit (D.map (toLocalization G ℤ_[p])) (innerRank D) ∧
        QuotientRankBound (D.map (toLocalization G ℤ_[p])) (innerRank D)) ∧
      ∀ A : Mat (LocalizedGroupAlgebra G ℤ_[p]) a c,
        QuotientRankLimit A (innerRank A) ∧ QuotientRankBound A (innerRank A) := by
  have hm : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  have : CharP (ResidueField ℤ_[p]) p := charP_residue p hm
  exact ⟨(thm_R0472.{0, v, w}).2.2.2 p ℤ_[p] G hG X b,
    fun {_ _} => (thm_R0472.{0, v, w}).2.2.1 p ℤ_[p] G hG X b⟩

end P0065
