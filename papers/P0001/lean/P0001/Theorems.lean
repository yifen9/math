import B0007.Verify
import B0012.Verify
import B0013.Verify

namespace P0001

theorem thm_algorithm : B0013.Statements.TapeSolver := B0013.R0043

theorem thm_reduction : B0013.Statements.TapeReduction := B0013.R0044

theorem thm_kernel : B0012.Statements.PolyKernel := B0012.R0038

theorem thm_twoblock : B0007.Statements.FailedCylinder := B0007.R0022

theorem thm_fourblock : B0013.Statements.SharpWidth := B0013.R0041

theorem thm_or : B0007.Statements.OrBound ∧ B0013.Statements.WideOr := ⟨B0007.R0024, B0013.R0042⟩

theorem thm_testsets : B0007.Statements.TwoBlocks := B0007.R0023

theorem thm_cores : B0012.Statements.SmallCores := B0012.R0037

section

open B0012.Statements

theorem prop_outer_cert : ∀ (f : CNF) (X : Finset ℕ) (q : Block) (d k : ℕ) (a : Assignment),
    Width f d → 2 ≤ d → (X ∪ q.2).card ≤ k → Fails X q f.toFinset a →
      ∃ I ⊆ vars f.toFinset, Disjoint I (remaining X q) ∧
        I.card ≤ (1 + 2 * (2 * d + 3) ^ (d - 2)) * d * (k + 1) ^ (1 + (d - 1) * (d - 2)) ∧
        ∀ b : Assignment, (∀ i ∈ I, b i = a i) → Fails X q f.toFinset b :=
  B0012.R0039.1

theorem cor_width_three_upper : ∀ k, Suffices k (57 * (k + 1) ^ 3) := B0012.R0039.2.1

theorem prop_width_three_lower : ∀ k s, 36 ≤ k → 22 ^ 3 * s < k ^ 3 → ¬ Suffices k s :=
  B0012.R0039.2.2

theorem prop_width_three_or : OrEncoding := B0012.R0040

end

end P0001
