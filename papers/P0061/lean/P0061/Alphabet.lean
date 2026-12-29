module

public import P0061.Theorems

@[expose] public section

namespace P0061

open B0080 B0175 MeasureTheory

theorem pos_of_isProbabilityMeasure {G : Type*} [Group G] (n : ℕ) (μ : Measure (G → Fin n))
    [IsProbabilityMeasure μ] : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have : IsEmpty (G → Fin 0) := ⟨fun x => (x 1).elim0⟩
    exact absurd (Measure.eq_zero_of_isEmpty μ) (IsProbabilityMeasure.ne_zero μ)
  · exact h

theorem pos_of_realizesEntropySequences {p : ℕ} {G : Type} [Group G]
    (h : RealizesEntropySequences p G) :
    ∃ τ : MulAut G, ∀ L : ℝ, 0 < L → ∃ n : ℕ, 0 < n ∧ ∃ (X : Set (G → Fin n))
      (μ : Measure (G → Fin n)), IsClosed X ∧ (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧
      IsProbabilityMeasure μ ∧ μ X = 1 ∧ (∀ g : G, μ.map (fun x h => x (g⁻¹ * h)) = μ) ∧
      ∀ a : ℕ → ℝ, (∀ b, 0 ≤ a b ∧ a b ≤ L) → ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
        (∀ j, ∃ e, (c j).index = p ^ e) ∧ ∀ b : ℕ,
          soficMeasureEntropy μ (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ b))) = a b ∧
          soficTopologicalEntropy X
            (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ b))) = a b := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨τ, fun L hL => ?_⟩
  obtain ⟨n, X, μ, h1, h2, h3, h4, h5, h6⟩ := hτ L hL
  exact ⟨n, pos_of_isProbabilityMeasure n μ, X, μ, h1, h2, h3, h4, h5, h6⟩

end P0061
