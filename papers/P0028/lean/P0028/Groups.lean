module

public import P0028.Theorems
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace P0028

open B0039 B0039.Statements

theorem countable_of_fg (Γ : Type) [Group Γ] (hΓ : Group.FG Γ) : Countable Γ := by
  obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 hΓ
  have : Countable α := Finite.to_countable
  exact hφ.countable

theorem cor_finitely_generated_finite_or_not_sofic : NoHadamardExpanders →
    ∀ (Γ : Type) [Group Γ], Group.FG Γ → HadamardFixedPointProperty Γ →
      Finite Γ ∨ ¬ IsSofic Γ := by
  intro hH Γ _ hfg hFP
  have : Countable Γ := countable_of_fg Γ hfg
  exact thm_sofic_fixed_points.2 hH Γ hFP

theorem countable_of_presented_quotient {d : ℕ} (rels : Set (FreeGroup (Fin d)))
    (Γ : Type) [Group Γ] (π : PresentedGroup rels →* Γ) (hπ : Function.Surjective π) :
    Countable Γ := by
  have : Countable (PresentedGroup rels) := (PresentedGroup.mk_surjective rels).countable
  exact hπ.countable

theorem residuallyFinite_of_residuallyP (p : ℕ) (hp : p.Prime) (Γ : Type) [Group Γ]
    (h : ∀ g : Γ, g ≠ 1 → ∃ H : Subgroup Γ, H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧ g ∉ H) :
    Group.ResiduallyFinite Γ := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  obtain ⟨H, -, ⟨e, he⟩, hgH⟩ := h g hg
  exact ⟨H, ⟨by rw [he]; exact pow_ne_zero e hp.ne_zero⟩, hgH⟩

theorem cor_residually_p_quotient_proper_action : NoHadamardExpanders →
    ∀ (d p : ℕ) (rels : Set (FreeGroup (Fin d))) (Γ : Type) [Group Γ]
      (π : PresentedGroup rels →* Γ), Function.Surjective π → p.Prime →
      (∀ g : Γ, g ≠ 1 → ∃ H : Subgroup Γ, H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧ g ∉ H) →
      ∃ (X : HadamardSpace) (_ : Nonempty X) (_ : TopologicalSpace.SeparableSpace X)
        (ρ : Γ →* (X ≃ᵢ X)), MetricallyProper ρ := by
  intro hH d p rels Γ _ π hπ hp h
  have : Countable Γ := countable_of_presented_quotient rels Γ π hπ
  have : Group.ResiduallyFinite Γ := residuallyFinite_of_residuallyP p hp Γ h
  exact thm_sofic_proper_actions.2 hH Γ

end P0028
