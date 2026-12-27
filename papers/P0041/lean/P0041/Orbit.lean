module

public import B0120

public section

namespace P0041

open Module

theorem cor_irreducible {K V G : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : Representation K G V)
    (hρ : ∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) → P = ⊥ ∨ P = ⊤) (A H : Submodule K V) :
    (∑ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ)) / Fintype.card G ≤
      finrank K A * finrank K H / finrank K V := by
  have h := B0120.R0289.2.2 K V G ρ A H (finrank K A / finrank K V) fun P hP => by
    rcases hρ P hP with rfl | rfl
    · simp
    · rw [inf_top_eq, finrank_top]
      rcases eq_or_ne (finrank K V) 0 with hV | hV
      · have hA : finrank K A = 0 := by
          have := Submodule.finrank_le A
          rw [hV] at this
          omega
        simp [hA]
      · rw [div_mul_cancel₀ _ (by exact_mod_cast hV)]
  calc _ ≤ _ := h
    _ = _ := by ring

theorem map_top_rep {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : Representation K G V) (g : G) : (⊤ : Submodule K V).map (ρ g) = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]
  intro v
  refine ⟨ρ g⁻¹ v, ?_⟩
  show (ρ g * ρ g⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

theorem average_finrank_top {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : Representation K G V) :
    (∑ g, (finrank K ↥((⊤ : Submodule K V).map (ρ g) ⊓ ⊤) : ℝ)) / Fintype.card G =
      finrank K V := by
  have e : ∀ g, (finrank K ↥((⊤ : Submodule K V).map (ρ g) ⊓ ⊤) : ℝ) = finrank K V := fun g => by
    rw [map_top_rep, inf_top_eq, finrank_top]
  rw [Finset.sum_congr rfl fun g _ => e g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

theorem orbit_bound_eq_top {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : Representation K G V) :
    (∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) →
      (finrank K ↥((⊤ : Submodule K V) ⊓ P) : ℝ) + finrank K ↥((⊤ : Submodule K V) ⊓ P) -
        finrank K P ≤ finrank K V) ∧
    (∀ δ : ℝ, (∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) →
      (finrank K ↥((⊤ : Submodule K V) ⊓ P) : ℝ) + finrank K ↥((⊤ : Submodule K V) ⊓ P) -
        finrank K P ≤ δ) → (finrank K V : ℝ) ≤ δ) ∧
    (∑ g, (finrank K ↥((⊤ : Submodule K V).map (ρ g) ⊓ ⊤) : ℝ)) / Fintype.card G =
      finrank K V ∧
    (finrank K V : ℝ) = finrank K (⊤ : Submodule K V) -
      (finrank K (⊤ : Submodule K V) : ℝ) ^ 2 / finrank K V + finrank K V := by
  refine ⟨fun P _ => ?_, fun δ hδ => ?_, average_finrank_top ρ, ?_⟩
  · rw [top_inf_eq]
    have : (finrank K P : ℝ) ≤ finrank K V := by exact_mod_cast Submodule.finrank_le P
    linarith
  · have h := hδ ⊤ fun g => (map_top_rep ρ g).le
    rw [inf_top_eq, finrank_top] at h
    linarith
  · rw [finrank_top]
    rcases eq_or_ne (finrank K V) 0 with h | h
    · rw [h]
      simp
    · have h' : (finrank K V : ℝ) ≠ 0 := by exact_mod_cast h
      rw [sq, mul_div_cancel_right₀ _ h']
      ring

theorem orbit_semistable_eq_top {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : Representation K G V) :
    (∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) →
      (finrank K ↥((⊤ : Submodule K V) ⊓ P) : ℝ) ≤ 1 * finrank K P) ∧
    (∑ g, (finrank K ↥((⊤ : Submodule K V).map (ρ g) ⊓ ⊤) : ℝ)) / Fintype.card G =
      1 * finrank K (⊤ : Submodule K V) := by
  refine ⟨fun P _ => le_of_eq (by rw [top_inf_eq, one_mul]), ?_⟩
  rw [average_finrank_top, finrank_top, one_mul]

end P0041
