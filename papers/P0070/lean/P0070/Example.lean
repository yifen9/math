module

public import B0190

public section

namespace P0070

open B0190 B0190.Statements B0190.Statements.Diagram

theorem example_levels {α : Type*} (P : Presentation α) (V : Type) [Fintype V]
    (hV : Fintype.card V = 2) (r : P.Name) (hl : (P.lhs r).length = 1)
    (hr : (P.rhs r).length = 2) :
    Nat.card (IndexedTuple V 2 1) = 2 ∧ Nat.card (IndexedTuple V 2 2) = 8 ∧
      ruleDimension P V 2 2 r 0 = 64 ∧ ruleDimension P V 2 2 r 1 = 16 ∧
      ruleDimension P V 2 2 r 2 = 4 ∧
      2 * ruleDimension P V 2 2 r 0 = 128 ∧ 8 * ruleDimension P V 2 2 r 1 = 128 ∧
      2 * ruleDimension P V 2 2 r 1 = 32 ∧ 8 * ruleDimension P V 2 2 r 2 = 32 := by
  have h1 : Nat.card (IndexedTuple V 2 1) = 2 := by
    show Nat.card ((Fin 1 → V) × (Fin (1 - 1) → Fin 2)) = 2
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := V), hV]
    simp
  have h2 : Nat.card (IndexedTuple V 2 2) = 8 := by
    show Nat.card ((Fin 2 → V) × (Fin (2 - 1) → Fin 2)) = 8
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := V), hV]
    simp
  have hd : ∀ j : Fin (2 + 1), ruleDimension P V 2 2 r j = levelDimension 2 8 2 j := by
    intro j
    unfold ruleDimension
    rw [hl, hr, h1, h2]
  refine ⟨h1, h2, ?_⟩
  simp only [hd]
  decide

end P0070
