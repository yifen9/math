module

public import P0055.Theorems

public section

namespace P0055

open Finset B0169.Statements

theorem rankBound_mono {d : ℕ} {f g : ℕ → ℕ} (h : RankBound d f) (hfg : ∀ R, f R ≤ g R) :
    RankBound d g := by
  intro p n R P T hp hP hT hc
  obtain ⟨m, Q, F, hm, hQ, hPF⟩ := h p n R P T hp hP hT hc
  exact ⟨m, Q, F, hm.trans (hfg R), hQ, hPF⟩

theorem symmetrisedProductsBound_mono {e : ℕ} {f g : ℕ → ℕ} (h : SymmetrisedProductsBound e f)
    (hfg : ∀ r, f r ≤ g r) : SymmetrisedProductsBound e g := by
  intro p _ V _ _ _ T r hTs hT
  obtain ⟨m, M, ℓ, k, S, c, hb, hrest⟩ := h p V T r hTs hT
  exact ⟨m, M, ℓ, k, S, c, hb.trans (hfg r), hrest⟩

theorem cor_cutoff_family (d : ℕ) (c : ℕ → ℕ)
    (hH : ∀ e : ℕ, 6 ≤ e → e ≤ d + 1 → SymmetrisedProductsBound e (fun r => c e * (r + 1))) :
    ∃ C : ℕ, ∀ j : ℕ, j ≤ d → RankBound j (fun R => C * R + 1) := by
  have hc : ∀ e, 6 ≤ e → e ≤ d + 1 →
      SymmetrisedProductsBound e (fun r => (∑ i ∈ range (d + 2), c i) * (r + 1)) :=
    fun e he6 he => symmetrisedProductsBound_mono (hH e he6 he) fun r =>
      Nat.mul_le_mul_right _ (single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
        (mem_range.2 (by omega)))
  have hj : ∀ j, ∃ C : ℕ, j ≤ d → RankBound j (fun R => C * R + 1) := by
    intro j
    by_cases hjd : j ≤ d
    · obtain ⟨C, hC⟩ := thm_transfer j _ fun e he6 he => hc e he6 (by omega)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hjd⟩
  choose C hC using hj
  refine ⟨∑ j ∈ range (d + 1), C j, fun j hjd => rankBound_mono (hC j hjd) fun R => ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (single_le_sum (f := C)
    (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))) 1

theorem cor_cutoff (d c : ℕ)
    (hH : ∀ e : ℕ, 6 ≤ e → e ≤ d + 1 → SymmetrisedProductsBound e (fun r => c * (r + 1))) :
    ∃ C : ℕ, ∀ j : ℕ, j ≤ d → RankBound j (fun R => C * R + 1) :=
  cor_cutoff_family d (fun _ => c) hH

end P0055
