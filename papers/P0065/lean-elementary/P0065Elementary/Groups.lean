module

public import P0065Elementary.Theorems

@[expose] public section

namespace P0065Elementary

open B0176 B0183 B0188 Filter Topology

universe v u w z

theorem cor_kernel_generators : B0188.Statements.PadicKernelGenerators.{v} :=
  B0188.padicKernelGenerators

theorem cor_coset_restriction_rank (p : ℕ) [Fact p.Prime] (G : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hg : IsProPGroup p G) (hv : TorsionFreeVirtualExtension p G) (H : Subgroup G)
    [CompactSpace H] (ho : IsOpen (H : Set G)) (hH : FreeByPadicIntegers p H)
    (k : Type u) [Field k] [CharP k p] (e : Fin H.index ≃ G ⧸ H) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G k) a c)
    (B : Mat (completedGroupAlgebra H k) (a * H.index) (c * H.index))
    (hB : IsCosetRestriction H e A B) : innerRank B = H.index * innerRank A := by
  obtain ⟨ch⟩ := IsProPGroup.separatingChain_of_finite_generation hg hv.1
  have hGk : HasIntegralApproximation G k := by
    intro m n M c
    exact ((thm_field_approximation.{v, u, 0, 0} p G hg (Or.inr hv) k).1.2 M).1.comp
      c.tendsto_atBot
  have hHp : IsProPGroup p H := IsProPGroup.subgroup H hg
  obtain ⟨f, hfc, hfs, X, -, hb⟩ := hH
  have hHk : HasIntegralApproximation H k := by
    intro m n M c
    exact ((thm_field_approximation.{v, u, 0, 0} p H hHp (Or.inl ⟨f, hfc, hfs, X, hb⟩) k).1.2
      M).1.comp c.tendsto_atBot
  have h1 := innerRank_cosetRestriction_le H ho e A B ch hHk hB
  have h2 := (integralApproximation_iff_cosetRank H ho e hHk ch).mp hGk A B hB
  exact (le_antisymm h1 h2).trans (Nat.mul_comm _ _)

end P0065Elementary
