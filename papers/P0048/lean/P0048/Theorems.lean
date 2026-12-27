module

public import B0139

public section

namespace P0048

open B0139.Statements

theorem thm_main : CommutantRankStability := B0139.R0336

theorem thm_main_le_one (N h : ℕ) (U : Fin h → Matrix (Fin N) (Fin N) ℂ) (hN : N ≤ 1) :
    (∀ W : Submodule ℂ (Fin N → ℂ), IsInvariantSubspace U W ∧ subspaceDist W W = 0) ∧
    (∀ (X : Matrix (Fin N) (Fin N) ℂ) j, U j * X = X * U j) ∧
    ∀ W : Submodule ℂ (Fin N → ℂ),
      (Module.finrank ℂ W : ℝ) * ((N : ℝ) - Module.finrank ℂ W) = 0 := by
  have hW : ∀ W : Submodule ℂ (Fin N → ℂ), (W = ⊥ ∧ Module.finrank ℂ W = 0) ∨
      (W = ⊤ ∧ Module.finrank ℂ W = N) := by
    intro W
    have hle : Module.finrank ℂ W ≤ N := by
      have := Submodule.finrank_le W
      rwa [Module.finrank_fin_fun] at this
    rcases Nat.eq_zero_or_pos (Module.finrank ℂ W) with h0 | h0
    · exact Or.inl ⟨Submodule.finrank_eq_zero.1 h0, h0⟩
    · have hNW : Module.finrank ℂ W = N := by omega
      refine Or.inr ⟨Submodule.eq_top_of_finrank_eq ?_, hNW⟩
      rw [Module.finrank_fin_fun]
      exact hNW
  refine ⟨fun W => ⟨fun j => ?_, ?_⟩, fun X j => ?_, fun W => ?_⟩
  · rcases hW W with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (Submodule.map_bot _).le
    · exact le_top
  · rw [subspaceDist, inf_idem]
    ring
  · have hs : ∀ a b : Fin N, a = b := fun a b => Fin.ext (by
      have := a.isLt
      have := b.isLt
      omega)
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs k a, hs b a, mul_comm]
  · rcases hW W with ⟨-, h0⟩ | ⟨-, h0⟩
    · rw [h0, Nat.cast_zero, zero_mul]
    · rw [h0, sub_self, mul_zero]

end P0048
