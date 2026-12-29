module

public import B0166

public section

namespace P0056

open B0166 Module

theorem thm_power_subspace_dimension : Statements.PowerSubspaceDimension := B0166.R0413

theorem thm_power_spaces_above_bound : Statements.PowerSpacesAboveBound := B0166.R0414

theorem thm_root_subspace_dimension : Statements.RootSubspaceDimension := B0166.R0415

theorem thm_semigroup_span_powers : Statements.SemigroupSpanPowers := B0166.R0416

theorem thm_source_bound : ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 0 < n →
    (CharZero F ∨ ∃ p a m : ℕ, p.Prime ∧ CharP F p ∧ n = p ^ a * m ∧ 1 ≤ m ∧ m < p) →
    PowerSubspaceInequality F n :=
  B0166.R0413.1

theorem thm_short_length : ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 1 ≤ n →
    ∀ (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
      (μ : BilinearProduct F A), IsAssociativeProduct μ →
      ProductsVanish (binaryProduct μ) (n + 1) →
      ∀ V : Submodule F A, NonzeroPowers μ n V → n * finrank F V ≤ finrank F A :=
  B0166.R0413.2.1

theorem thm_perfect_field : ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
    ∀ a : ℕ, 0 < a →
      (PowerSubspaceInequality F (p ^ a) ↔ Function.Surjective (fun t : F => t ^ p)) :=
  B0166.R0413.2.2.1

theorem thm_missing_root : ∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n →
    (∃ a : F, ∀ b : F, b ^ n ≠ a) →
    ∃ (μ : BilinearProduct F (Fin (2 * n - 1) → F)) (V : Submodule F (Fin (2 * n - 1) → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 1) ∧ finrank F V = 2 ∧
      NonzeroPowers μ n V ∧ finrank F (Fin (2 * n - 1) → F) < n * finrank F V :=
  B0166.R0413.2.2.2

theorem thm_target_seven : ∀ (F : Type) [Field F] [IsAlgClosed F], (2 : F) ≠ 0 →
    ∃ (μ : BilinearProduct F (Fin 7 → F)) (W : Submodule F (Fin 7 → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) 4 ∧ finrank F W = 4 ∧
      ConsistsOfPowers μ 2 W ∧ finrank F (Fin 7 → F) < 2 * finrank F W :=
  B0166.R0414.1

theorem thm_target_three : ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 3 ≤ n →
    (n : F) ≠ 0 →
    ∃ (μ : BilinearProduct F (Fin (3 * n - 1) → F)) (W : Submodule F (Fin (3 * n - 1) → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 2) ∧ finrank F W = 3 ∧
      ConsistsOfPowers μ n W ∧ finrank F (Fin (3 * n - 1) → F) < n * finrank F W :=
  B0166.R0414.2

theorem thm_root_bound : ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
    ∀ a b j : ℕ, 1 ≤ j → j < p →
      (IsAlgClosed F ∨ (j = 1 ∧ (b = 0 ∨ Function.Surjective (fun t : F => t ^ p)))) →
      ∀ (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
        (μ : BilinearProduct F A), IsCommAssocProduct μ → IsNilpotentProduct (binaryProduct μ) →
        ∀ U : Submodule F A, HasRootsWithNonzeroPower μ (p ^ a) (p ^ a * (p ^ b * j)) U →
          p ^ a * (p ^ b * j) * finrank F U ≤ finrank F A :=
  B0166.R0415.1

theorem thm_root_seven : ∀ (F : Type) [Field F] [IsAlgClosed F], (2 : F) ≠ 0 →
    ∃ (μ : BilinearProduct F (Fin 7 → F)) (W U : Submodule F (Fin 7 → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) 4 ∧ finrank F W = 4 ∧
      ConsistsOfPowers μ 2 W ∧ U ≤ W ∧ finrank F U = 3 ∧ HasRootsWithNonzeroPower μ 2 3 U ∧
      finrank F (Fin 7 → F) < 3 * finrank F U :=
  B0166.R0415.2

theorem thm_char_zero_classification : ∀ (F : Type) [Field F] [CharZero F] (n : ℕ), 0 < n →
    (SpanPowersNonzero F n ↔ n = 1 ∨ IsPrimePow n) :=
  B0166.R0416.1

theorem thm_signed_example : ∀ n : ℕ, 1 < n → ¬ IsPrimePow n →
    SignedZeroPowerExample n (2 * n) :=
  B0166.R0416.2.1

theorem thm_char_p_classification : ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
    ∀ n : ℕ, 0 < n →
      (SpanPowersNonzero F n ↔ ∃ a : ℕ, n = p ^ a) ∧
      ((¬ ∃ a : ℕ, n = p ^ a) →
        ∃ (S : Type) (_ : SemigroupWithZero S),
          IsMulCommutative S ∧ Finite S ∧ ProductsVanish (fun x y : S => x * y) (n + 1) ∧
          ∃ X : Finset S, X.card = 2 * p - 1 ∧ 0 ∉ X ∧ InjectivePowers n (X : Set S) ∧
            (∑ x ∈ X, contractedOf F x) ≠ 0 ∧ contractedPow n (∑ x ∈ X, contractedOf F x) = 0) :=
  B0166.R0416.2.2.1

theorem thm_signed_four : SignedZeroPowerExample 6 4 := B0166.R0416.2.2.2.1

theorem thm_signed_lower : ∀ (F : Type) [Field F] [CharZero F] (S : Type) [SemigroupWithZero S]
    [IsMulCommutative S] (X : Finset S) (ε : S → ℤ), 0 ∉ X → InjectivePowers 6 (X : Set S) →
    (∀ x ∈ X, ε x = 1 ∨ ε x = -1) →
    signedSum F X ε ≠ 0 → contractedPow 6 (signedSum F X ε) = 0 → 4 ≤ X.card :=
  B0166.R0416.2.2.2.2

end P0056
