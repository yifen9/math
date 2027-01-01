module

public import P0066.Theorems

@[expose] public section

namespace P0066

open B0182 B0058 MeasureTheory

theorem model_nilspace {Γ X : Type} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
    (μ : ProbabilityMeasure X) [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ)
    [∀ n, Fintype (E n)] (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
    (herg : Statements.IsErgodicAction Γ (μ : Measure X)) {k : ℕ}
    (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) k) :
    ∃ (π : X → cornerSupport Γ μ (k + 1)) (σ : cornerSupport Γ μ (k + 1) → X)
      (N : Nilspace (cornerSupport Γ μ (k + 1))),
      Measurable π ∧ Measurable σ ∧ (∀ᵐ x ∂(μ : Measure X), σ (π x) = x) ∧
      (∀ γ : Γ, ∀ᵐ x ∂(μ : Measure X), π (γ +ᵥ x) = γ +ᵥ π x) ∧
      ((μ : Measure X).map π).support = Set.univ ∧
      (∀ n, N.cube n = dynamicalCubes Γ n) ∧ HasClosedCubes N ∧ N.IsStep k ∧
      ∀ γ : Γ, B0063.Nilspace.IsTranslationOfHeight N 1 (γ +ᵥ ·) := by
  obtain ⟨π, σ, hπ, hσ, hi, he, hcoord, hs⟩ :=
    exists_equivariant_cornerSupport μ E hE hcover hord
  have hc := continuous_vadd_cornerSupport (Γ := Γ) μ (k + 1)
  have hu := eq_of_mem_support_cubeImage μ E hE hcover herg π hπ hcoord
  dsimp only at hu
  rw [support_map_cubeImage μ hπ he hc hs] at hu
  obtain ⟨z, hd⟩ := exists_denseRange_vadd_of_full_support herg hπ he hs
  let N : Nilspace (cornerSupport Γ μ (k + 1)) :=
    { cube := dynamicalCubes Γ
      comp_mem := fun _ hφ _ hmem => comp_mem_dynamicalCubes _ hφ hmem
      ergodic := mem_dynamicalCubes_one herg hπ he hs
      corner_completion := fun _ c h =>
        dynamicalCornerCompletion_of_unique_completion hc hu hd c h }
  have eq : ∀ n, N.cube n = dynamicalCubes Γ n := fun _ => rfl
  exact ⟨π, σ, N, hπ, hσ, hi, he, hs, eq, hasClosedCubes_of_dynamicalCubes eq, hu,
    fun γ => isTranslationOfHeight_of_dynamicalCubes eq γ (hc γ)⟩

end P0066
