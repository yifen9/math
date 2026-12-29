module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements Filter
open scoped ComplexOrder Topology

theorem thm_all : SmoothingLaminarFamilies := B0098.R0227

theorem thm_pure : SmoothingPureStates := B0098.R0228

theorem thm_laminar_typicality : LaminarTypicality := B0098.R0229

theorem thm_all_iff (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)) :
    Laminar F ↔ SimultaneousSmoothing Λ F :=
  (B0098.R0227 Λ F).1

theorem thm_all_filter (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ))
    (hF : Laminar F) (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (ρ : Matrix (Cfg X) (Cfg X) ℂ) (hρ : Subnormalised ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : Matrix (Cfg X) (Cfg X) ℂ, (1 - Nᴴ * N).PosSemidef ∧
      purifiedDistance ρ (N * ρ * Nᴴ) ≤ F.card * Real.sqrt (2 * ε) ∧
      ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S ρ) ≤
        minEntropy (marginal X S (N * ρ * Nᴴ)) :=
  (B0098.R0227 Λ F).2 hF X ρ hρ ε hε

theorem thm_pure_iff (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)) :
    (∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) ↔ SimultaneousSmoothingPure Λ F :=
  (B0098.R0228 Λ F).1

theorem thm_pure_vector (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ))
    (hF : ∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) (X : Λ → Type) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (ψ : Cfg X → ℂ) (hψ : (star ψ ⬝ᵥ ψ).re ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : Cfg X → ℂ, (star φ ⬝ᵥ φ).re ≤ (star ψ ⬝ᵥ ψ).re ∧
      purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ≤
        F.card * Real.sqrt (2 * ε) ∧
      ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) ≤
        minEntropy (marginal X S (vecMulVec φ (star φ))) :=
  (B0098.R0228 Λ F).2 hF X ψ hψ ε hε

theorem cor_typicality_slacks (Λ : Type) [Fintype Λ] [DecidableEq Λ] (X : Λ → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ρ : Matrix (Cfg X) (Cfg X) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (L : Finset (Finset Λ)) (hL : Laminar L)
    (ε : ℝ) (hε : 0 < ε) (δ : Finset Λ → ℝ) (hδ : ∀ T ∈ L, 0 < δ T) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Ψ : Matrix (Cfg fun i => Fin n → X i) (Cfg fun i => Fin n → X i) ℂ,
        Ψ.PosSemidef ∧ Ψ.trace = 1 ∧ traceNorm (Ψ - tensorPow X n ρ) ≤ ε ∧
        ∀ T ∈ L, (marginal (fun i => Fin n → X i) T Ψ *
            marginal (fun i => Fin n → X i) T Ψ).trace.re ≤
          (2 : ℝ) ^ (-((n : ℝ) * (entropyOf (marginal X T ρ) / Real.log 2 - δ T))) := by
  by_cases hne : L.Nonempty
  · have hd : 0 < L.inf' hne δ := (Finset.lt_inf'_iff hne).mpr hδ
    obtain ⟨N, hN⟩ := B0098.R0229 Λ X ρ hρ htr L hL ε hε _ hd
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨Ψ, hΨ, hΨtr, hΨn, hT⟩ := hN n hn
    refine ⟨Ψ, hΨ, hΨtr, hΨn, fun T hTL => (hT T hTL).trans ?_⟩
    have hle : L.inf' hne δ ≤ δ T := Finset.inf'_le δ hTL
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  · obtain ⟨N, hN⟩ := B0098.R0229 Λ X ρ hρ htr L hL ε hε 1 one_pos
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨Ψ, hΨ, hΨtr, hΨn, -⟩ := hN n hn
    exact ⟨Ψ, hΨ, hΨtr, hΨn, fun T hTL => absurd ⟨T, hTL⟩ hne⟩

end P0009Marginal
