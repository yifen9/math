module

public import B0029

public section

namespace P0029

open B0029.Statements

theorem thm_main : LayerIntervals := B0029.R0070

theorem thm_upper : ∀ n d q : ℕ, d ≤ n → (∃ P, Partitions n d q P) →
    q ≤ d + (n - d) / (d + 1) :=
  thm_main.1

theorem thm_exact_quadratic : ∀ n d : ℕ, 1 ≤ d → d ≤ n → n ≤ d ^ 2 + 5 * d + 2 →
    ∃ P, Partitions n d (d + (n - d) / (d + 1)) P :=
  thm_main.2.1

theorem thm_exact_small_degree : ∀ n d : ℕ, 1 ≤ d → d ≤ 3 → d ≤ n →
    ∃ P, Partitions n d (d + (n - d) / (d + 1)) P :=
  thm_main.2.2.1

theorem thm_linear : ∀ n d : ℕ, 1 ≤ d → d ≤ n →
    ∃ P, Partitions n d (n / (d + 3) + (d - 1) / 2) P :=
  thm_main.2.2.2.1

theorem thm_approx : ∀ n d : ℕ, 1 ≤ d → d ≤ n → ∃ q : ℕ,
    d * (d + (n - d) / (d + 1) - q) ≤ 5 * ((n - d) / (d + 1)) + 2 * d ∧
      ∃ P, Partitions n d q P :=
  thm_main.2.2.2.2.1

theorem thm_sqrt : ∀ n d : ℕ, 1 ≤ d → ∃ P, Partitions n d (Nat.sqrt (4 * (n + 1)) - 2) P :=
  thm_main.2.2.2.2.2

end P0029
