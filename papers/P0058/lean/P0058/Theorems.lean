module

public import B0178

public section

namespace P0058

open B0178 B0178.Statements

theorem thm_main : FiniteJointCharacteristicSets := B0178.R0457

theorem thm_necessity : ∀ (c : Set ℕ) (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    HasCharacteristicSets M c c c c → c.Finite ∧ c ⊆ primes :=
  thm_main.1

theorem thm_existence : ∀ c : Set ℕ, c.Finite → c ⊆ primes →
    ∃ (n : ℕ) (M : Matroid (Fin n)), (c = ∅ → n = 102) ∧ M.E = Set.univ ∧
      IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
        ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
          (ν : Finset (Fin n) → R), IsMatroidValuation M ν →
            ∃ a : Fin n → R, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c :=
  thm_main.2

end P0058
