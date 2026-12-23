module

public import B0067

@[expose] public section

namespace P0014Code

open B0047 B0067

theorem thm_code : Statements.LinearCodeRealisation := B0067.R0143

theorem lem_card_filter_curry {ι β F : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] [Fintype F] [DecidableEq F] (R : ι → (β → F) → Prop)
    [∀ j, DecidablePred (R j)] :
    (Finset.univ.filter fun x : ι × β → F => ∀ j, R j fun b => x (j, b)).card =
      ∏ j, (Finset.univ.filter (R j)).card :=
  card_filter_curry R

theorem lem_card_filter_sum {α β F : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype F] [DecidableEq F] (R₁ : (α → F) → Prop) (R₂ : (β → F) → Prop)
    [DecidablePred R₁] [DecidablePred R₂] :
    (Finset.univ.filter fun x : α ⊕ β → F =>
      R₁ (fun a => x (.inl a)) ∧ R₂ (fun b => x (.inr b))).card =
      (Finset.univ.filter R₁).card * (Finset.univ.filter R₂).card :=
  card_filter_sum R₁ R₂

theorem norm_sq_codeState {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q]
    (P : (κ → Fin q) → Prop) [DecidablePred P] (α : ℝ) :
    ∑ x, ‖codeState P α x‖ ^ 2 = α ^ 2 * (Finset.univ.filter P).card := by
  have h : ∀ x, ‖codeState P α x‖ ^ 2 = α ^ 2 * (if P x then 1 else 0) := by
    intro x
    unfold codeState
    split_ifs <;> simp
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_boole]

theorem norm_code : ∑ x : Register → Fin 3, ‖uniformSuperposition code x‖ ^ 2 = 1 := by
  rw [uniformSuperposition_code]
  exact (norm_sq_codeState (q := 3) RegisterCode amplitude).trans amplitude_sq

theorem cor_five_state :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (p : κ → Party5) (ψ : (κ → Fin 3) → ℂ),
      ∑ x, ‖ψ x‖ ^ 2 = 1 ∧ ∀ S : Finset Party5,
        10 * boundary5 S = entropy (Finset.univ.filter fun i => p i ∈ S) ψ / Real.log 3 :=
  ⟨Register, inferInstance, inferInstance, place, uniformSuperposition code, norm_code,
    fun S => (entropy_code_eq S).symm⟩

end P0014Code
