module

public import P0052.Basic

@[expose] public section

namespace P0052

open B0163.Statements Matrix

universe u v

def IsIrreducibleRep {k : Type*} [Field k] {Γ : Type*} [Group Γ] {D : ℕ}
    (π : Γ →* GL (Fin D) k) : Prop :=
  ∀ S : Submodule k (Fin D → k),
    (∀ g, S.map (toLin' (π g : Matrix (Fin D) (Fin D) k)) ≤ S) → S = ⊥ ∨ S = ⊤

theorem cor_degree_normalised (k : Type u) [Field k] (Γ : Type v) [Group Γ] (δ : ℝ)
    (hδ : 0 < δ)
    (hN : ∀ d : ℕ, 0 < d → ∀ f : Γ → GL (Fin d) k,
      (∀ x y, (((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank : ℝ) ≤ δ * d) →
      ∃ ρ : Γ →* GL (Fin d) k,
        ∀ x, (((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℝ) ≤ 1 / 8 * d)
    (D : ℕ) (π : Γ →* GL (Fin D) k) (hπ : IsIrreducibleRep π) : D ≤ ⌈4 / δ⌉₊ + 8 := by
  by_contra hD
  push Not at hD
  obtain ⟨f, hf, hfar⟩ := B0163.irreducible_gives_far_near_representation k Γ D π hπ
  have hD1 : 0 < D - 1 := by omega
  have hceil : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.cast_nonneg _
  have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hDbig : (⌈4 / δ⌉₊ : ℝ) + 8 < D := by exact_mod_cast hD
  have h4 : (4 : ℝ) ≤ δ * ((D - 1 : ℕ) : ℝ) := by
    rw [hcast]
    have h5 : 4 / δ ≤ (D : ℝ) - 1 := by linarith
    have h6 := (div_le_iff₀ hδ).1 h5
    linarith
  obtain ⟨ρ, hρ⟩ := hN (D - 1) hD1 f fun x y => by
    have h7 : (((f (x * y) : Matrix (Fin (D - 1)) (Fin (D - 1)) k) - f x * f y).rank : ℝ) ≤ 4 := by
      exact_mod_cast hf x y
    linarith
  obtain ⟨x, hx⟩ := hfar ρ
  have h8 := hρ x
  rw [hcast] at h8
  linarith

theorem cor_degree_linear (k : Type u) [Field k] (Γ : Type v) [Group Γ] (C : ℕ)
    (hC : LinearRankStable k Γ C) (D : ℕ) (π : Γ →* GL (Fin D) k) (hπ : IsIrreducibleRep π) :
    D ≤ 8 * C + 5 := by
  obtain ⟨f, hf, hfar⟩ := B0163.irreducible_gives_far_near_representation k Γ D π hπ
  obtain ⟨ρ, hρ⟩ := hC (D - 1) 4 f hf
  obtain ⟨x, hx⟩ := hfar ρ
  have h1 : (((f x : Matrix (Fin (D - 1)) (Fin (D - 1)) k) - ρ x).rank : ℝ) ≤
      ((C * 4 : ℕ) : ℝ) := by
    exact_mod_cast hρ x
  push_cast at h1
  have h3 : (D : ℝ) ≤ 8 * C + 5 := by linarith
  exact_mod_cast h3

theorem cor_unbounded (k : Type u) [Field k] (Γ : Type v) [Group Γ]
    (h : ∀ N : ℕ, ∃ D : ℕ, N < D ∧ ∃ π : Γ →* GL (Fin D) k, IsIrreducibleRep π) :
    ¬ NormalisedUniformRankStable k Γ ∧ ∀ C : ℕ, ¬ LinearRankStable k Γ C := by
  refine ⟨fun hN => ?_, fun C hC => ?_⟩
  · obtain ⟨δ, hδ, hδ'⟩ := hN (1 / 8) (by norm_num)
    obtain ⟨D, hD, π, hπ⟩ := h (⌈4 / δ⌉₊ + 8)
    have := cor_degree_normalised k Γ δ hδ hδ' D π hπ
    omega
  · obtain ⟨D, hD, π, hπ⟩ := h (8 * C + 5)
    have := cor_degree_linear k Γ C hC D π hπ
    omega

theorem cor_necessity (k : Type u) [Field k] [CharZero k] (Γ : Type v) [Group Γ] [Group.FG Γ]
    [Group.ResiduallyFinite Γ] :
    (NormalisedUniformRankStable k Γ →
      ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
    ((∃ C : ℕ, LinearRankStable k Γ C) →
      ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) :=
  ⟨B0163.virtually_abelian_of_normalisedUniformRankStable, fun ⟨C, hC⟩ =>
    B0163.virtually_abelian_of_normalisedUniformRankStable
      (B0163.normalisedUniformRankStable_of_linear C hC)⟩

end P0052
