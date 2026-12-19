import B0013.Verify

namespace P0001.Statements
open B0013.Statements

/-- g(n)^r ≤ B · f(n)^(r-1) for all large n; with f = id this says g(n) = O(n^(1-1/r)) -/
def PowerBound (r : ℕ) (g f : ℕ → ℕ) : Prop :=
  ∃ B K : ℕ, ∀ n, K ≤ n → g n ^ r ≤ B * f n ^ (r - 1)

def SparseSH : Prop :=
  ∃ c : ℕ, ∀ r : ℕ, 0 < r → ∀ g : ℕ → ℕ, PowerBound r g id → ¬ ∃ (m : Model) (P : Polynomial ℕ),
    ∀ (n M : ℕ) (f : Three n M), 0 < M → M ≤ c * n → ∃ b : Bool,
      Halts m (sourceWord f) b (2 ^ g n * P.eval n) ∧ (b = true ↔ HasSolution f)

def FourBlockSH : Prop :=
  SparseSH → ∀ d : ℕ, 3 ≤ d → ∀ r : ℕ, 0 < r → ∀ h : ℕ → ℕ,
    PowerBound r h (fun k => k ^ (1 + (d - 1) * (d - 2))) →
    ¬ ∃ (m : Model) (P : Polynomial ℕ), ∀ w : List Bool, ∃ b : Bool,
      Halts m w b (2 ^ h (decodedCount w) * P.eval w.length) ∧ (b = true ↔ Accepts d w)

def MinimalPair (F G : Finset (List Literal)) : Prop :=
  (¬ ∃ a : Assignment, ∀ c ∈ F ∪ G, Holds c a) ∧
    ∀ F' ⊂ F, ∃ a : Assignment, ∀ c ∈ F' ∪ G, Holds c a

end P0001.Statements
