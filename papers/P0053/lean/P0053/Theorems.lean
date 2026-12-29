module

public import B0167

public section

namespace P0053

open Finset Real B0167 B0167.Statements

theorem thm_bounded_field : BoundedFieldTruncatedProfile := B0167.R0418

theorem thm_interchange : InterchangeVersusOneParticle := B0167.R0417

theorem thm_marginal : MarginalEntropyPermanentColouring := B0167.R0419

theorem thm_marginal_permanent : ∀ (K : ℝ), 1 ≤ K → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 1 ≤ A i j ∧ A i j ≤ K) → ∀ ν : Equiv.Perm (Fin n) → ℝ, IsLaw ν →
      ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i) ≤
        (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (permanentLaw A) :=
  B0167.R0419.1

theorem thm_marginal_colouring : ∀ (K : ℝ), 1 ≤ K → ∀ (n s : ℕ) (k : Fin s → ℕ)
    (A : Fin n → Fin s → ℝ), (∀ x a, 1 ≤ A x a ∧ A x a ≤ K) →
    ∀ (Q : Finset (Fin n)) (τ : Fin n → Fin s),
      let E := (colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x
      E.Nonempty → ∀ ν : (Fin n → Fin s) → ℝ, IsLaw ν → (∀ σ ∉ E, ν σ = 0) →
        ∑ x ∈ univ \ Q,
            relEntropy (siteMarginal ν x) (siteMarginal (condLaw (fieldLaw k A) E) x) ≤
          (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (condLaw (fieldLaw k A) E) :=
  B0167.R0419.2

theorem cor_interchange_le_one_particle (n : ℕ) (hn : 2 ≤ n) (w : Matrix (Fin n) (Fin n) ℝ)
    (hw : B0118.IsWeight w) : interchangeConstant w ≤ oneParticleConstant w :=
  interchangeConstant_le_oneParticleConstant hn hw

end P0053
