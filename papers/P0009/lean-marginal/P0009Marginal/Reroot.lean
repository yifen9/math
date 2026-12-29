module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

theorem not_crossing_of_related {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {F L : Finset (Finset Λ)} (hL : Laminar L)
    (hmem : ∀ S ∈ F, S ∈ L ∨ Finset.univ \ S ∈ L) :
    ∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T := by
  intro S hS T hT hST
  have key : ∀ A B : Finset Λ, A ∈ L → B ∈ L → ¬ Crossing A B :=
    fun A B hA hB h => not_nested_of_crossing h (hL A hA B hB)
  rcases hmem S hS with h1 | h1 <;> rcases hmem T hT with h2 | h2
  · exact key _ _ h1 h2 hST
  · exact key _ _ h1 h2 ((crossing_compl_right S T).mpr hST)
  · exact key _ _ h1 h2 ((crossing_compl_left S T).mpr hST)
  · exact key _ _ h1 h2
      ((crossing_compl_left S _).mpr ((crossing_compl_right S T).mpr hST))

theorem reroot_nonempty {Λ : Type} [Fintype Λ] [DecidableEq Λ] (r : Λ) {S : Finset Λ}
    (hS : S.Nonempty) : (reroot r S).Nonempty := by
  unfold reroot
  split_ifs with h
  · exact Finset.sdiff_nonempty.mpr fun hsub => h.2 (Finset.univ_subset_iff.mp hsub)
  · exact hS

theorem reroot_mem {Λ : Type} [Fintype Λ] [DecidableEq Λ] (r : Λ) (F : Finset (Finset Λ)) :
    ∀ S ∈ F, S ∈ F.image (reroot r) ∨ Finset.univ \ S ∈ F.image (reroot r) := by
  intro S hS
  have hm := Finset.mem_image_of_mem (reroot r) hS
  unfold reroot at hm
  split_ifs at hm
  · exact Or.inr hm
  · exact Or.inl hm

theorem pure_smoothing_related (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (F L : Finset (Finset Λ)) (hL : Laminar L) (hmem : ∀ S ∈ F, S ∈ L ∨ Finset.univ \ S ∈ L)
    (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ψ : Cfg X → ℂ)
    (hψ : (star ψ ⬝ᵥ ψ).re ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : Cfg X → ℂ, (star φ ⬝ᵥ φ).re ≤ (star ψ ⬝ᵥ ψ).re ∧
      purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ≤
        L.card * Real.sqrt (2 * ε) ∧
      ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) ≤
        minEntropy (marginal X S (vecMulVec φ (star φ))) := by
  have hρ := subnormalised_vecMulVec hψ
  obtain ⟨N, hN, hP, hS⟩ := laminar_smoothing_bound Λ L hL X _ hρ ε hε
  have hσ := mul_vecMulVec_mul N ψ
  have hnorm : (star (N *ᵥ ψ) ⬝ᵥ (N *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ ψ).re := by
    rw [← trace_vecMulVec_star (N *ᵥ ψ), ← trace_vecMulVec_star ψ, ← hσ, trace_mul_cycle]
    exact re_trace_mul_le hN hρ.1
  refine ⟨N *ᵥ ψ, hnorm, ?_, fun S hSF => ?_⟩
  · rw [← hσ]
    exact hP
  · rcases hmem S hSF with h | h
    · rw [← hσ]
      exact hS S h
    · have hc := complement_smoothing Λ X ψ S ε hψ
      have hc' := complement_smoothing Λ X (N *ᵥ ψ) S ε (hnorm.trans hψ)
      have hm : minEntropy (marginal X S (vecMulVec (N *ᵥ ψ) (star (N *ᵥ ψ)))) =
          minEntropy (marginal X Sᶜ (vecMulVec (N *ᵥ ψ) (star (N *ᵥ ψ)))) := by
        unfold minEntropy
        rw [hc'.1]
      rw [hc.2.2, hm, ← hσ]
      rw [← Finset.compl_eq_univ_sdiff] at h
      exact hS _ h

theorem thm_pure_reroot (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ))
    (hF : ∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) (r : Λ)
    (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ψ : Cfg X → ℂ)
    (hψ : (star ψ ⬝ᵥ ψ).re ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : Cfg X → ℂ, (star φ ⬝ᵥ φ).re ≤ (star ψ ⬝ᵥ ψ).re ∧
      purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ≤
        (F.image (reroot r)).card * Real.sqrt (2 * ε) ∧
      ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) ≤
        minEntropy (marginal X S (vecMulVec φ (star φ))) :=
  pure_smoothing_related Λ F _ ((reroot_laminar Λ r F).1 hF).1 (reroot_mem r F) X ψ hψ ε hε

end P0009Marginal
