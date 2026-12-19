import B0013.Verify

namespace P0001.Statements
open B0013.Statements

def LittleO (h g : ℕ → ℕ) : Prop := ∀ ε : ℕ, 0 < ε → ∃ K, ∀ k, K ≤ k → ε * h k ≤ g k

def SparseETH : Prop :=
  ∃ c : ℕ, ∀ g : ℕ → ℕ, LittleO g id → ¬ ∃ (m : Model) (P : Polynomial ℕ),
    ∀ (n M : ℕ) (f : Three n M), 0 < M → M ≤ c * n → ∃ b : Bool,
      Halts m (sourceWord f) b (2 ^ g n * P.eval n) ∧ (b = true ↔ HasSolution f)

def FourBlockETH : Prop :=
  SparseETH → ∀ d : ℕ, 3 ≤ d → ∀ h : ℕ → ℕ,
    LittleO h (fun k => k ^ (1 + (d - 1) * (d - 2))) →
    ¬ ∃ (m : Model) (P : Polynomial ℕ), ∀ w : List Bool, ∃ b : Bool,
      Halts m w b (2 ^ h (decodedCount w) * P.eval w.length) ∧ (b = true ↔ Accepts d w)

def MinimalPair (F G : Finset (List Literal)) : Prop :=
  (¬ ∃ a : Assignment, ∀ c ∈ F ∪ G, Holds c a) ∧
    ∀ F' ⊂ F, ∃ a : Assignment, ∀ c ∈ F' ∪ G, Holds c a

end P0001.Statements
