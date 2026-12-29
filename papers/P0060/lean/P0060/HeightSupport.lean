module

public import P0060.Basic

public section

namespace P0060

open B0034.Statements

theorem finite_support_log_sup_minor {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (Function.support fun v : NumberField.FinitePlace K =>
      Real.log (Finset.univ.sup' Finset.univ_nonempty
        fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2))).Finite := by
  have hfin : (⋃ p ∈ {p : Finset (Fin n) × Finset (Fin n) | minor A p.1 p.2 ≠ 0},
      Function.mulSupport fun v : NumberField.FinitePlace K => v (minor A p.1 p.2)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun p hp =>
      NumberField.FinitePlace.hasFiniteMulSupport (x := minor A p.1 p.2) hp
  refine hfin.subset fun v hv => ?_
  rw [Function.mem_support] at hv
  by_contra hvS
  have hone : ∀ p : Finset (Fin n) × Finset (Fin n), minor A p.1 p.2 ≠ 0 →
      v (minor A p.1 p.2) = 1 := by
    intro p hp
    by_contra hne
    exact hvS (Set.mem_iUnion₂.mpr ⟨p, hp, hne⟩)
  have hle : ∀ p : Finset (Fin n) × Finset (Fin n), v (minor A p.1 p.2) ≤ 1 := by
    intro p
    by_cases hp : minor A p.1 p.2 = 0
    · rw [hp, map_zero]
      exact zero_le_one
    · exact (hone p hp).le
  have hsup : (Finset.univ.sup' Finset.univ_nonempty
      fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun p _ => hle p) ?_
    refine Finset.le_sup'_of_le _ (Finset.mem_univ ((∅, ∅) : Finset (Fin n) × Finset (Fin n))) ?_
    simp only [B0034.minor_empty, map_one, le_refl]
  exact hv (by simp only [hsup, Real.log_one])

end P0060
