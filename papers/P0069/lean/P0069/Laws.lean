module

public import P0069.Theorems

public section

namespace P0069

open B0189 B0189.Statements

theorem cor_radiusLaws {a : ℝ} (ha : 1 < a) :
    petzRenyiRadius a (edgeless 1) = 1 ∧
    (∀ G H : Graph, petzRenyiRadius a (disjointUnion G H) =
      petzRenyiRadius a G + petzRenyiRadius a H) ∧
    ∀ G H : Graph, petzRenyiRadius a (strongProduct G H) =
      petzRenyiRadius a G * petzRenyiRadius a H := by
  have hq0 : 0 < (a - 1)⁻¹ := inv_pos.2 (by linarith)
  set q := (a - 1)⁻¹
  have hne : ∀ G : Graph, (powerTraceValues q G.rel).Nonempty := fun G =>
    powerTraceValues_nonempty hq0 G.refl
  refine ⟨?_, fun G H => ?_, fun G H => ?_⟩
  · rw [petzRenyiRadius_eq_sInf_powerTraceValues ha]
    exact le_antisymm (csInf_le (powerTraceValues_bddBelow _ _)
      (one_mem_powerTraceValues_edgeless q)) (le_csInf ⟨1, one_mem_powerTraceValues_edgeless q⟩
        fun c hc => one_le_of_mem_powerTraceValues ha (G := edgeless 1) one_pos hc)
  · rw [petzRenyiRadius_eq_sInf_powerTraceValues ha, petzRenyiRadius_eq_sInf_powerTraceValues ha,
      petzRenyiRadius_eq_sInf_powerTraceValues ha, powerTraceValues_disjointUnion]
    obtain ⟨a₁, ha₁⟩ := hne G
    obtain ⟨a₂, ha₂⟩ := hne H
    exact le_antisymm
      (csInf_le_add (hne G) (hne H) (powerTraceValues_bddBelow _ _)
        fun x hx y hy => add_mem_powerTraceValues_sumRel hq0 G H hx hy)
      (le_csInf ⟨_, add_mem_powerTraceValues_sumRel hq0 G H ha₁ ha₂⟩
        fun c hc => le_of_mem_powerTraceValues_sumRel hq0 G H hc)
  · rw [petzRenyiRadius_eq_sInf_powerTraceValues ha, petzRenyiRadius_eq_sInf_powerTraceValues ha,
      petzRenyiRadius_eq_sInf_powerTraceValues ha, powerTraceValues_strongProduct]
    obtain ⟨a₁, ha₁⟩ := hne G
    obtain ⟨a₂, ha₂⟩ := hne H
    exact le_antisymm
      (csInf_le_mul (hne G) (hne H) (powerTraceValues_bddBelow _ _)
        (fun _ hx => hx.1) (fun _ hy => hy.1)
        fun x hx y hy => mul_mem_powerTraceValues_prod hx hy)
      (le_csInf ⟨_, mul_mem_powerTraceValues_prod ha₁ ha₂⟩
        fun c hc => le_of_mem_powerTraceValues_prod hq0 G H hc)

end P0069
