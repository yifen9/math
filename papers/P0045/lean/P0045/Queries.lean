module

public import P0045.Theorems

@[expose] public section

namespace P0045

open B0113 Finset

theorem cor_adaptive_cost {Ω : Type} [Fintype Ω] [DecidableEq Ω] {h r : ℕ}
    (hΩ : h + 2 ^ h * (2 * r + 1) ≤ Fintype.card Ω) :
    IsLeast {q | ∃ t : DTree Ω, (∀ x, t.cost x ≤ q) ∧ Robust t.eval h r} (h + 2 * r + 1) :=
  ⟨(adaptive_threshold hΩ).2 le_rfl, fun q hq => by
    obtain ⟨t, hc, hrob⟩ := hq
    exact adaptive_lower hc hrob⟩

theorem cor_support_cost {Ω : Type} [Fintype Ω] [DecidableEq Ω] {h r : ℕ}
    (hΩ : 2 * (h + r) + 1 ≤ Fintype.card Ω) :
    IsLeast {q | ∃ (U : Finset Ω) (f : Word Ω → Bool),
      U.card ≤ q ∧ B0113.DependsOn f U ∧ Robust f h r} (2 * (h + r) + 1) := by
  refine ⟨(nonadaptive_threshold h r _).2 (le_min le_rfl hΩ), fun q hq => ?_⟩
  exact ((nonadaptive_threshold h r q).1 hq).trans (min_le_left _ _)

theorem cor_one_batch (h r N : ℕ) : Feasible 1 h r N ↔ h = 0 ∧ 2 * r + 1 ≤ N := by
  have key := nonadaptive_threshold (Ω := Fin N) h r (h + 2 * r + 1)
  rw [Fintype.card_fin] at key
  change (∃ f : Word (Fin N) → Bool, Batched 0 (h + 2 * r + 1) f ∧ Robust f h r) ↔ _
  constructor
  · rintro ⟨f, ⟨U, hU, hd⟩, hrob⟩
    have := key.1 ⟨U, f, hU, hd, hrob⟩
    rw [le_min_iff] at this
    omega
  · rintro ⟨rfl, hN⟩
    obtain ⟨U, f, hU, hd, hrob⟩ := key.2 (by rw [le_min_iff]; omega)
    exact ⟨f, ⟨U, hU, hd⟩, hrob⟩

theorem robust_add_zero {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Word Ω → Bool} {h r : ℕ}
    (hf : Robust f h r) : Robust f (h + r) 0 := by
  intro S hS b
  obtain ⟨S1, hS1, hc⟩ := exists_subset_card_eq (min_le_right h S.card)
  obtain ⟨z, hz⟩ := hf S1 (by rw [hc]; exact min_le_left _ _) b
  refine ⟨z, fun x hx => hz x (le_trans (distOff_le_card (T := S \ S1) fun i hi hne => ?_) ?_)⟩
  · refine mem_sdiff.2 ⟨?_, hi⟩
    by_contra hiS
    have hpos : 0 < distOff S x z := by
      unfold distOff
      exact card_pos.2 ⟨i, by simp [hiS, hne]⟩
    omega
  · rw [card_sdiff_of_subset hS1, hc]
    omega

end P0045
