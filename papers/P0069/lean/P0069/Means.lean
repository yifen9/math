module

public import P0069.Theorems

public section

namespace P0069

open B0189 B0189.Statements Matrix Filter Topology
open scoped InnerProductSpace ComplexOrder

theorem cor_means {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ} (hS : S.PosDef) :
    ∃ (z : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (μ : Fin d → ℝ),
      (∀ j, S *ᵥ ⇑(z j) = μ j • ⇑(z j)) ∧
      (∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
        ∃ (u : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (l : Fin d → ℝ),
          (∀ i, ρ *ᵥ ⇑(u i) = l i • ⇑(u i)) ∧
          (∀ a : ℝ, 1 < a → expPetzRenyiDivergence a ρ S =
            (∑ i, ∑ j, (l i * ‖⟪z j, u i⟫_ℂ‖ ^ 2) * (l i / μ j) ^ (a - 1)) ^ (a - 1)⁻¹) ∧
          (ρ.trace = 1 → ∃ M : ℝ,
            Tendsto (fun a : ℝ => expPetzRenyiDivergence a ρ S) atTop (𝓝 M) ∧
            (∀ i j, 0 < l i * ‖⟪z j, u i⟫_ℂ‖ ^ 2 → l i / μ j ≤ M) ∧
            ∃ i j, 0 < l i * ‖⟪z j, u i⟫_ℂ‖ ^ 2 ∧ l i / μ j = M) ∧
          (ρ.trace = 1 → ∀ a b : ℝ, 1 < a → a ≤ b →
            expPetzRenyiDivergence a ρ S ≤ expPetzRenyiDivergence b ρ S)) ∧
    ∀ a b : ℝ, 1 < a → a ≤ b → ∀ G : Graph, petzRenyiRadius a G ≤ petzRenyiRadius b G := by
  refine ⟨hS.1.eigenvectorBasis, hS.1.eigenvalues, hS.1.mulVec_eigenvectorBasis,
    fun ρ hρ => ⟨hρ.1.eigenvectorBasis, hρ.1.eigenvalues, hρ.1.mulVec_eigenvectorBasis,
      fun a ha => ?_, fun htr => tendsto_expPetzRenyiDivergence hρ htr hS,
      fun htr a b ha hab => expPetzRenyiDivergence_mono hρ htr hS ha hab⟩,
    fun a b ha hab G => petzRenyiRadius_mono ha hab G⟩
  rw [expPetzRenyiDivergence_eq hρ hS ha, Fintype.sum_prod_type]

end P0069
