module

public import B0165

@[expose] public section

namespace P0054

open B0165 Finset Real

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
  {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → K × K} {Y : Ω → LineHyperplane K}

theorem exists_binaryForm_vanishing (hQ : 4 ≤ Fintype.card K) (t : K) :
    ∃ φ : {φ : K → ZMod 2 // IsBinaryForm φ}, φ.1 t = 0 := by
  have hd : (if t = 0 then 1 else t) ≠ 0 := by
    split_ifs with ht
    · exact one_ne_zero
    · exact ht
  have hc := card_binaryForms_vanishing hd
  have hpos : 0 < (univ.filter fun φ : {φ : K → ZMod 2 // IsBinaryForm φ} =>
      φ.1 (if t = 0 then 1 else t) = 0).card := by
    rw [hc]
    omega
  obtain ⟨φ, hφ⟩ := card_pos.1 hpos
  simp only [mem_filter, mem_univ, true_and] at hφ
  refine ⟨φ, ?_⟩
  by_cases ht : t = 0
  · rw [ht]
    exact additive_map_zero φ.2.1
  · simpa [ht] using hφ

omit [CharP K 2] in
theorem exists_pos_of_lineIncidence (hμ : IsLaw μ) (hE : IsUniformEdge lineIncidence μ X Y)
    {p : K × K} {r : LineHyperplane K} (hpr : lineIncidence p r) :
    ∃ ω, 0 < μ ω ∧ X ω = p ∧ Y ω = r := by
  have hN : (0 : ℝ) < edgeCount (lineIncidence (K := K)) := by
    exact_mod_cast hE.edgeCount_pos hμ
  have hl := hE p r
  simp only [hpr, ↓reduceIte] at hl
  have hl0 : 0 < law μ (fun ω => (X ω, Y ω)) (p, r) := by
    rw [hl]
    positivity
  unfold law at hl0
  obtain ⟨ω, hω, hlt⟩ := exists_lt_of_sum_lt (sum_const_zero.trans_lt hl0)
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω
  exact ⟨ω, hlt, hω.1, hω.2⟩

theorem cor_line_common_part (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) {S : Type} (g : (K × K) × (Option K × K) → S)
    (h : LineHyperplane K → S) (hgh : ∀ ω, 0 < μ ω → g (X ω, (Y ω).1) = h (Y ω)) :
    ∃ f : Option K × K → S, ∀ ω, 0 < μ ω → g (X ω, (Y ω).1) = f (Y ω).1 := by
  have key : ∀ (l : Option K × K) (t : K), g (linePoint l t, l) = g (linePoint l 0, l) := by
    intro l t
    obtain ⟨φ, hφt⟩ := exists_binaryForm_vanishing hQ t
    have h1 : lineIncidence (linePoint l t) ((l, φ, 0) : LineHyperplane K) := ⟨t, rfl, hφt⟩
    have h2 : lineIncidence (linePoint l 0) ((l, φ, 0) : LineHyperplane K) :=
      ⟨0, rfl, additive_map_zero φ.2.1⟩
    obtain ⟨ω₁, hp₁, hx₁, hy₁⟩ := exists_pos_of_lineIncidence hμ hE h1
    obtain ⟨ω₂, hp₂, hx₂, hy₂⟩ := exists_pos_of_lineIncidence hμ hE h2
    have e1 := hgh ω₁ hp₁
    have e2 := hgh ω₂ hp₂
    rw [hx₁, hy₁] at e1
    rw [hx₂, hy₂] at e2
    exact e1.trans e2.symm
  refine ⟨fun l => g (linePoint l 0, l), fun ω hω => ?_⟩
  obtain ⟨t, ht, -⟩ := hE.edge hμ.1 hω
  rw [← ht]
  exact key _ t

end

end P0054
