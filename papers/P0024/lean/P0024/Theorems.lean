module

public import B0061

public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements

universe u

theorem thm_rank : RandomSubmatrixRank.{u} := B0061.R0129

theorem thm_minors : KroneckerMinorCount.{u} := B0061.R0130

theorem thm_rank_limit (K : Type u) [Field K] :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K), IsUnit A → ¬ IsMonomial A →
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
          |bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k -
              min a b| ≤ ε ∧
            bernoulliAvg a b
                (fun I J => |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b|) ≤ ε ∧
            uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊b * (d : ℝ) ^ k⌋₊
                (fun I J => |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b|) ≤ ε :=
  (thm_rank.{u} K).1

theorem thm_rank_monomial (K : Type u) [Field K] :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K), IsMonomial A →
      ∀ (k : ℕ) (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) = a * b * (d : ℝ) ^ k :=
  (thm_rank.{u} K).2.1

theorem thm_rank_triangular (K : Type u) [Field K] :
    ∀ (k : ℕ) (a b : ℝ), 0 < a → a < b → b < 1 →
      bernoulliAvg a b (fun I J =>
          if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (1 : ℝ)
          else 0) ≤
        1 - a * (1 - b) + 2 / ((b - a) ^ 2 * 2 ^ k) :=
  (thm_rank.{u} K).2.2

theorem thm_minors_growth (K : Type u) [Field K] (d : ℕ) (A : Matrix (Fin d) (Fin d) K) :
    IsUnit A → ¬ IsMonomial A →
      Tendsto (fun k : ℕ => Real.logb 2 (minorCount (kronPow A k)) / (d : ℝ) ^ k) atTop
          (𝓝 2) ∧
        ∀ a : ℝ, 0 < a → a < 1 →
          Tendsto (fun k : ℕ =>
              Real.logb 2 (minorCountOfSize (kronPow A k) ⌊a * (d : ℝ) ^ k⌋₊) / (d : ℝ) ^ k)
            atTop (𝓝 (2 * (-(a * Real.logb 2 a) - (1 - a) * Real.logb 2 (1 - a)))) :=
  (thm_minors.{u} K d A).1

theorem thm_minors_monomial (K : Type u) [Field K] (d : ℕ) (A : Matrix (Fin d) (Fin d) K) :
    IsMonomial A → ∀ k : ℕ, minorCount (kronPow A k) = 2 ^ d ^ k :=
  (thm_minors.{u} K d A).2

end P0024
