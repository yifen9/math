module

public import P0031Rigidity.Theorems

public section

namespace P0031Rigidity

open Finset Matrix B0034.Statements B0092.Statements

universe u v

theorem cor_sofic_iff_minor_models_field (G : Type u) [Group G] (k : Type v) [Field k] :
    IsSofic G ↔ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n := by
  obtain ⟨h1, h2, -, -⟩ := thm_sofic_rank_models.{u, v} G
  constructor
  · intro hs
    exact h1.mp hs k
  · intro hk
    refine h2.mpr ⟨fun _ => (1 / 4 : ℝ), fun _ _ => by norm_num, fun F ε hε => ?_⟩
    obtain ⟨n, A, hn, hA1, hm, hsep, hc⟩ := hk F ε hε
    refine ⟨k, inferInstance, n, A, hn, hA1, hm, fun g hg hg1 => ?_, hc⟩
    have := hsep g hg hg1
    show (1 / 4 : ℝ) * n ≤ (A g - 1).rank
    linarith

theorem cor_sofic_iff_height_models_numberField (G : Type u) [Group G] (K : Type v) [Field K]
    [NumberField K] :
    IsSofic G ↔ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g, graphHeight (A g) = n / 2 * Real.log 2 := by
  obtain ⟨-, -, h3, h4⟩ := thm_sofic_rank_models.{u, v} G
  constructor
  · intro hs
    exact h3.mp hs K
  · intro hK
    refine h4.mpr ⟨fun _ => (1 / 4 : ℝ), fun _ _ => by norm_num, fun F ε hε => ?_⟩
    obtain ⟨n, A, hn, hA1, hm, hsep, hh⟩ := hK F ε hε
    refine ⟨K, inferInstance, inferInstance, n, A, hn, hA1, hm, fun g hg hg1 => ?_,
      fun g _ => ?_⟩
    · have := hsep g hg hg1
      show (1 / 4 : ℝ) * n ≤ (A g - 1).rank
      linarith
    · rw [hh g]
      have := mul_nonneg hε.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith

theorem cor_sofic_iff_height_bound_models_numberField (G : Type u) [Group G] (K : Type v)
    [Field K] [NumberField K] :
    IsSofic G ↔ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, graphHeight (A g) ≤ (Real.log 2 / 2 + ε) * n := by
  obtain ⟨-, -, -, h4⟩ := thm_sofic_rank_models.{u, v} G
  constructor
  · intro hs F ε hε
    obtain ⟨n, A, hn, hA1, hm, hsep, hh⟩ :=
      (cor_sofic_iff_height_models_numberField G K).mp hs F ε hε
    refine ⟨n, A, hn, hA1, hm, hsep, fun g _ => ?_⟩
    rw [hh g]
    have := mul_nonneg hε.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  · intro hK
    refine h4.mpr ⟨fun _ => (1 / 4 : ℝ), fun _ _ => by norm_num, fun F ε hε => ?_⟩
    obtain ⟨n, A, hn, hA1, hm, hsep, hh⟩ := hK F ε hε
    refine ⟨K, inferInstance, inferInstance, n, A, hn, hA1, hm, fun g hg hg1 => ?_, hh⟩
    have := hsep g hg hg1
    show (1 / 4 : ℝ) * n ≤ (A g - 1).rank
    linarith

end P0031Rigidity
