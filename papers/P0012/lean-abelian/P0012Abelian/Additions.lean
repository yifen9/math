module

public import P0012Abelian.Stability

public section

namespace P0012Abelian

open B0041.Statements B0065.Statements

universe u

theorem cor_flexible_optimal_finite : ∀ d : ℕ, 2 ≤ d → ∀ θ : ℝ, 1 / 2 < θ →
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ s : Fin d → Equiv.Perm (Fin n),
      ∃ Y : Type u, Finite Y ∧ ∃ ζ : Fin n → Y, Function.Injective ζ ∧
        ∃ t : Fin d → Equiv.Perm Y, PairwiseCommuting t ∧
          ((Nat.card {p : Fin d × Fin n // ζ (s p.1 p.2) ≠ t p.1 (ζ p.2)} : ℝ) +
            d * Nat.card {y // y ∉ Set.range ζ}) / n ≤ C * commDefect s ^ θ := by
  rintro d hd θ hθ ⟨C, hC⟩
  refine cor_flexible_optimal.{u} d hd θ hθ ⟨C, fun n hn s => ?_⟩
  obtain ⟨Y, -, ζ, hζ, t, ht, hle⟩ := hC n hn s
  refine ⟨Y, ζ, hζ, t, ht, le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hle⟩
  exact le_add_of_nonneg_right (by positivity)

theorem cor_flexible_two_enlarged :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ s : Fin 2 → Equiv.Perm (Fin n),
      (∃ t : Fin 2 → Equiv.Perm (Fin n), PairwiseCommuting t ∧
        (Nat.card {p : Fin 2 × Fin n // s p.1 p.2 ≠ t p.1 p.2} : ℝ) / n ≤
          C * commDefect s ^ (1 / 2 : ℝ)) ∧
      ∃ Y : Type, Finite Y ∧ ∃ ζ : Fin n → Y, Function.Injective ζ ∧
        ∃ t : Fin 2 → Equiv.Perm Y, PairwiseCommuting t ∧
          ((Nat.card {p : Fin 2 × Fin n // ζ (s p.1 p.2) ≠ t p.1 (ζ p.2)} : ℝ) +
            2 * Nat.card {y // y ∉ Set.range ζ}) / n ≤ C * commDefect s ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := cor_flexible_two
  refine ⟨C, fun n hn s => ?_⟩
  obtain ⟨t, ht, h⟩ := hC n hn s
  have h0 : Nat.card {y : Fin n // y ∉ Set.range (id : Fin n → Fin n)} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun y => y.2 ⟨y.1, rfl⟩⟩)
  have hc : Nat.card {p : Fin 2 × Fin n // id (s p.1 p.2) ≠ t p.1 (id p.2)} =
      Nat.card {p : Fin 2 × Fin n // s p.1 p.2 ≠ t p.1 p.2} := rfl
  refine ⟨⟨t, ht, h⟩, Fin n, inferInstance, id, Function.injective_id, t, ht, ?_⟩
  rw [hc, h0, Nat.cast_zero, mul_zero, add_zero]
  exact h

end P0012Abelian
