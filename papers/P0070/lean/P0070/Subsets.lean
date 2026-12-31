module

public import P0070.Corollaries

@[expose] public section

namespace P0070

noncomputable section

open B0190 B0190.Statements
open B0062.Statements (IsSofic IsLinearSofic)

universe v w

def subsetPresentation (n : ℕ) (S : Set (Finset (Fin n))) : Presentation (Fin n ⊕ S) where
  Name := S
  lhs I := ((List.finRange n).filter fun i => decide (i ∈ (I : Finset (Fin n)))).map Sum.inl
  rhs I := [Sum.inr I]

def subsetBase (n : ℕ) (S : Set (Finset (Fin n))) : List (Fin n ⊕ S) :=
  (List.finRange n).map Sum.inl

def subsetGroups {n : ℕ} {S : Set (Finset (Fin n))} (K : S → Type v) : Fin n ⊕ S → Type v :=
  Sum.elim (fun _ => PUnit) K

instance subsetGroups.group {n : ℕ} {S : Set (Finset (Fin n))} (K : S → Type v)
    [∀ I, Group (K I)] : ∀ x, Group (subsetGroups K x)
  | .inl _ => inferInstanceAs (Group PUnit)
  | .inr I => inferInstanceAs (Group (K I))

theorem subsetPresentation_nonempty {n : ℕ} {S : Set (Finset (Fin n))}
    (hS : ∀ I ∈ S, I.Nonempty) (r : (subsetPresentation n S).Name) :
    (subsetPresentation n S).lhs r ≠ [] ∧ (subsetPresentation n S).rhs r ≠ [] := by
  refine ⟨?_, List.cons_ne_nil _ _⟩
  obtain ⟨i, hi⟩ := hS r.1 r.2
  intro h
  have hm : Sum.inl i ∈ (subsetPresentation n S).lhs r :=
    List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩, rfl⟩
  rw [h] at hm
  simp at hm

theorem subsetBase_reachable {n : ℕ} (S : Set (Finset (Fin n))) (I : S) :
    ∃ c, ReachableWord (subsetPresentation n S) .braided (subsetBase n S) c ∧
      (Sum.inr I : Fin n ⊕ S) ∈ c := by
  let p : Fin n → Bool := fun i => decide (i ∈ (I : Finset (Fin n)))
  let y : List (Fin n ⊕ S) := ((List.finRange n).filter fun i => !p i).map Sum.inl
  have hp : ((List.finRange n).filter p ++ (List.finRange n).filter fun i => !p i).Perm
      (List.finRange n) := List.filter_append_perm p (List.finRange n)
  have h0 : ReachableWord (subsetPresentation n S) .braided (subsetBase n S)
      ([] ++ (subsetPresentation n S).input (I, true) ++ y) := by
    refine ReachableWord.rearrange (.refl _) ?_
    show List.Perm _ _
    have := (hp.map (Sum.inl : Fin n → Fin n ⊕ S)).symm
    simpa [subsetBase, subsetPresentation, Presentation.input, y, p] using this
  refine ⟨_, ReachableWord.step [] y (I, true) h0, ?_⟩
  simp [subsetPresentation, Presentation.output]

theorem subset_letters_iff {n : ℕ} (S : Set (Finset (Fin n))) (K : S → Type v)
    [∀ I, Group (K I)] (C : (T : Type v) → [Group T] → Prop) (hC : C PUnit) :
    (∀ c x, ReachableWord (subsetPresentation n S) .braided (subsetBase n S) c → x ∈ c →
      C (subsetGroups K x)) ↔ ∀ I, C (K I) := by
  refine ⟨fun h I => ?_, fun h c x _ _ => ?_⟩
  · obtain ⟨c, hc, hI⟩ := subsetBase_reachable S I
    exact h c (Sum.inr I) hc hI
  · cases x with
    | inl _ => exact hC
    | inr I => exact h I

theorem cor_subsets (n : ℕ) (S : Set (Finset (Fin n))) (hS : ∀ I ∈ S, I.Nonempty)
    (K : S → Type v) [∀ I, Group (K I)] :
    (IsSofic (pictureProduct (subsetPresentation n S) (subsetGroups K) .braided
        (subsetBase n S)) ↔ ∀ I, IsSofic (K I)) ∧
    ∀ (k : Type w) [Field k],
      IsLinearSofic k (pictureProduct (subsetPresentation n S) (subsetGroups K) .braided
        (subsetBase n S)) ↔ ∀ I, IsLinearSofic k (K I) := by
  obtain ⟨hs, hk, -⟩ := (thm_criterion.{0, v, w}).1 _ (subsetPresentation n S) (subsetGroups K)
    .braided (subsetBase n S) (subsetPresentation_nonempty hS)
  have hU : IsSofic PUnit.{v + 1} := sofic_of_locallyEmbeddable locallyEmbeddable_of_subsingleton
  refine ⟨hs.trans (subset_letters_iff S K (fun T _ => IsSofic T) hU), fun k _ => ?_⟩
  exact (hk k).trans (subset_letters_iff S K (fun T _ => IsLinearSofic k T)
    (isLinearSofic_of_isSofic k hU))

end

end P0070
