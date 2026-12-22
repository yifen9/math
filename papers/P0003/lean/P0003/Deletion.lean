import P0003.Operator

namespace P0003

open B0010 B0010.Statements

variable {n : ℕ}

def deletionStep (k : ℕ) (S S' : Family n) : Prop :=
  ∃ U s, S U s ∧ ¬ operator k S U s ∧
    S' = fun V t => S V t ∧ (⟨V, t⟩ : Σ V : Finset (Fin n), Partial V) ≠ ⟨U, s⟩

theorem exists_deletion_terminal (k : ℕ) (S : Family n) :
    ∃ T, Relation.ReflTransGen (deletionStep k) S T ∧ ∀ T', ¬ deletionStep k T T' := by
  by_cases hS : ∃ S', deletionStep k S S'
  · obtain ⟨S', hS'⟩ := hS
    obtain ⟨T, hT, ht⟩ := exists_deletion_terminal k S'
    exact ⟨T, .head hS' hT, ht⟩
  · exact ⟨S, .refl, fun T' h => hS ⟨T', h⟩⟩
termination_by (sectionSet S).card
decreasing_by
  obtain ⟨U, s, hs, -, rfl⟩ := hS'
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (sectionSet_mono fun _ _ h => h.1)).2
    ⟨⟨U, s⟩, mem_sectionSet.2 hs, fun h => (mem_sectionSet.1 h).2 rfl⟩)

theorem deletion_greatestFixpoint (F : CNF n) (k : ℕ) :
    (∃ T, Relation.ReflTransGen (deletionStep k) (localHom F k) T ∧
      ∀ T', ¬ deletionStep k T T') ∧
    ∀ T, Relation.ReflTransGen (deletionStep k) (localHom F k) T →
      (∀ T', ¬ deletionStep k T T') →
        T = greatestFixpoint F k ∧ ((∃ U s, T U s) ↔ CohomologicallyConsistent F k) := by
  obtain ⟨-, -, hfix, hL, hmax, hcc, -⟩ := prop_operator F k
  refine ⟨exists_deletion_terminal k _, fun T h hT => ?_⟩
  have inv : Subfamily (greatestFixpoint F k) T ∧ Subfamily T (localHom F k) := by
    clear hT
    induction h with
    | refl => exact ⟨hL, fun _ _ h => h⟩
    | tail _ hst ih =>
      obtain ⟨U, s, -, hns, rfl⟩ := hst
      refine ⟨fun V t ht => ⟨ih.1 V t ht, fun e => ?_⟩, fun V t ht => ih.2 V t ht.1⟩
      cases e
      exact hns (operator_mono ih.1 _ _ (by rwa [hfix]))
  have e : T = greatestFixpoint F k := family_ext (hmax T inv.2 (family_ext (fun _ _ h => h.1)
    fun U s hs => Classical.byContradiction fun hn => hT _ ⟨U, s, hs, hn, rfl⟩)) inv.1
  rw [e]
  exact ⟨rfl, hcc⟩

end P0003
