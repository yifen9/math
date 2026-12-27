module

public import B0119.Verify
import Mathlib.Tactic.Ring

public section

namespace P0018Twisted

open B0058 B0063 B0119

attribute [local instance] neZero_of_prime

universe u

theorem thm_twisted : B0119.Statements.TwistedProductNilspaces.{u} := B0119.R0284

theorem thm_thresholds : B0119.Statements.HomogeneousNilspaceStepThresholds.{u} := B0119.R0285

theorem cor_card (p : ℕ) : Nat.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem cor_not_abelian (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : p + 2 ≤ k) :
    ∃ N : Nilspace (ZMod p × ZMod p × ZMod p), N.IsStep k ∧ N.IsHomogeneous p ∧
      ∀ (A : Type u) [AddCommGroup A] (G : ℕ → AddSubgroup A), IsFiltration G →
        ∀ e : ZMod p × ZMod p × ZMod p ≃ A,
          ¬ CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨twistedNilspace p 1 le_rfl, isStep_of_le (isStep_twistedNilspace le_rfl) (by omega),
    isHomogeneous_twistedNilspace le_rfl, fun _ _ _ hG _ => not_isIsomorphism_twistedCubes hG⟩

theorem cor_not_subabelian (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : p + 3 ≤ k) :
    ∃ N : Nilspace (ZMod p × ZMod p × ZMod p), N.IsStep k ∧ N.IsHomogeneous p ∧
      ∀ (A : Type u) [AddCommGroup A] (f : ZMod p × ZMod p × ZMod p → A),
        N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f → ¬ Function.Injective f := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = p + 1 + b := ⟨k - (p + 1), by omega⟩
  exact ⟨twistedNilspace p b (by omega), isStep_twistedNilspace (by omega),
    isHomogeneous_twistedNilspace (by omega),
    fun A _ f hf => not_injective_of_isMorphism_twistedCubes p hp b (by omega) A f hf⟩

theorem cor_twisted_one_subabelian (p : ℕ) (hp : p.Prime) :
    ∃ (A : Type) (_ : AddCommGroup A) (f : ZMod p × ZMod p × ZMod p → A),
      Function.Injective f ∧ (twistedCubes p 1).IsMorphism (CubeStructure.degree (p + 2) A) f := by
  have : Fact p.Prime := ⟨hp⟩
  exact subabelianHomogeneousNilspaces p hp (p + 2) le_rfl _ (twistedNilspace p 1 le_rfl)
    (isStep_of_le (isStep_twistedNilspace le_rfl) (by omega)) (isHomogeneous_twistedNilspace le_rfl)

end P0018Twisted
