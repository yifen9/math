module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

theorem purifiedDistance_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    purifiedDistance ρ σ ≤ 1 := by
  unfold purifiedDistance
  calc Real.sqrt (1 - fidelity ρ σ ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (fidelity ρ σ)])
    _ = 1 := Real.sqrt_one

theorem minEntropy_zero {ι : Type} [Fintype ι] [DecidableEq ι] :
    minEntropy (0 : Matrix ι ι ℂ) = ⊤ := by
  have hlam : lamMax (0 : Matrix ι ι ℂ) ≤ 0 := by
    rcases isEmpty_or_nonempty ι with _ | _
    · unfold lamMax
      split_ifs
      · rw [Real.iSup_of_isEmpty]
      · exact le_rfl
    · refine (lamMax_le_iff isHermitian_zero 0).mpr ?_
      rw [zero_smul, sub_zero]
      exact PosSemidef.zero
  unfold minEntropy
  rw [ite_eq_left hlam]

theorem marginal_zero {Λ : Type} [Fintype Λ] [DecidableEq Λ] (X : Λ → Type)
    [∀ i, Fintype (X i)] (S : Finset Λ) :
    marginal X S (0 : Matrix (Cfg X) (Cfg X) ℂ) = 0 := by
  ext u u'
  simp [marginal]

theorem thm_all_filter_trivial (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ))
    (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (ρ : Matrix (Cfg X) (Cfg X) ℂ) (hρ : Subnormalised ρ) (ε : ℝ) :
    (1 ≤ F.card * Real.sqrt (2 * ε) →
      (1 - (0 : Matrix (Cfg X) (Cfg X) ℂ)ᴴ * 0).PosSemidef ∧
      purifiedDistance ρ (0 * ρ * (0 : Matrix (Cfg X) (Cfg X) ℂ)ᴴ) ≤ F.card * Real.sqrt (2 * ε) ∧
      ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S ρ) ≤
        minEntropy (marginal X S (0 * ρ * (0 : Matrix (Cfg X) (Cfg X) ℂ)ᴴ))) ∧
    (F = ∅ →
      (1 - (1 : Matrix (Cfg X) (Cfg X) ℂ)ᴴ * 1).PosSemidef ∧
      purifiedDistance ρ (1 * ρ * (1 : Matrix (Cfg X) (Cfg X) ℂ)ᴴ) ≤ F.card * Real.sqrt (2 * ε) ∧
      ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S ρ) ≤
        minEntropy (marginal X S (1 * ρ * (1 : Matrix (Cfg X) (Cfg X) ℂ)ᴴ))) := by
  refine ⟨fun hc => ⟨?_, (purifiedDistance_le_one _ _).trans hc, fun S _ => ?_⟩,
    fun hF => ⟨?_, ?_, fun S hS => ?_⟩⟩
  · rw [conjTranspose_zero, Matrix.mul_zero, sub_zero]
    exact PosSemidef.one
  · rw [Matrix.zero_mul, Matrix.zero_mul, marginal_zero, minEntropy_zero]
    exact le_top
  · rw [conjTranspose_one, Matrix.mul_one, sub_self]
    exact PosSemidef.zero
  · rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, purifiedDistance_self hρ, hF,
      Finset.card_empty, Nat.cast_zero, zero_mul]
  · rw [hF] at hS
    exact absurd hS (Finset.notMem_empty S)

theorem thm_pure_vector_trivial (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ))
    (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ψ : Cfg X → ℂ)
    (hψ : (star ψ ⬝ᵥ ψ).re ≤ 1) (ε : ℝ) :
    (1 ≤ F.card * Real.sqrt (2 * ε) →
      (star (0 : Cfg X → ℂ) ⬝ᵥ 0).re ≤ (star ψ ⬝ᵥ ψ).re ∧
      purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec (0 : Cfg X → ℂ) (star (0 : Cfg X → ℂ))) ≤
        F.card * Real.sqrt (2 * ε) ∧
      ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) ≤
        minEntropy (marginal X S (vecMulVec (0 : Cfg X → ℂ) (star (0 : Cfg X → ℂ))))) ∧
    (F = ∅ →
      (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ ψ).re ∧
      purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec ψ (star ψ)) ≤
        F.card * Real.sqrt (2 * ε) ∧
      ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) ≤
        minEntropy (marginal X S (vecMulVec ψ (star ψ)))) := by
  have h0 : vecMulVec (0 : Cfg X → ℂ) (star (0 : Cfg X → ℂ)) = 0 := by
    ext i j
    simp [vecMulVec_apply]
  refine ⟨fun hc => ⟨?_, (purifiedDistance_le_one _ _).trans hc, fun S _ => ?_⟩,
    fun hF => ⟨le_rfl, ?_, fun S hS => ?_⟩⟩
  · rw [star_zero, zero_dotProduct, Complex.zero_re]
    exact (Complex.le_def.mp (dotProduct_star_self_nonneg ψ)).1
  · rw [h0, marginal_zero, minEntropy_zero]
    exact le_top
  · rw [purifiedDistance_self (subnormalised_vecMulVec hψ), hF, Finset.card_empty,
      Nat.cast_zero, zero_mul]
  · rw [hF] at hS
    exact absurd hS (Finset.notMem_empty S)

end P0009Marginal
