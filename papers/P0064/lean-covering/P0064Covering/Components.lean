module

public import P0064Covering.Theorems

public section

noncomputable section

namespace P0064Covering

open B0184 B0185

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B]

theorem excess_of_component {P : Table A B} (hP : IsLaw P) {j : Finset (A × B)}
    (hj : j ∈ components P) {c : ℝ} (hc : c ≤ T (componentLaw P j)) :
    componentEntropy P + componentWeight P j * c ≤ T P := by
  have hw0 : ∀ i, 0 ≤ componentWeight P i := fun i => by
    unfold componentWeight prob
    exact Finset.sum_nonneg fun z _ => hP.1 z
  have hs : componentWeight P j * T (componentLaw P j) ≤
      ∑ i ∈ components P, componentWeight P i * T (componentLaw P i) :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hw0 i) (T_nonneg _)) hj
  have hm := mul_le_mul_of_nonneg_left hc (hw0 j)
  rw [T_components hP]
  linarith

theorem cor_component_excess_rows {P : Table A B} (hP : IsLaw P) {j : Finset (A × B)}
    (hj : j ∈ components P) {x x' : A}
    (hd : ∀ y, ¬ (0 < componentLaw P j (x, y) ∧ 0 < componentLaw P j (x', y))) :
    componentEntropy P + componentWeight P j *
      (((∑ y, componentLaw P j (x, y)) * ∑ y, componentLaw P j (x', y)) ^ 2 / 6) ≤ T P := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := thm_component_criterion _ (component_isLaw hP hj)
  obtain ⟨hb, -⟩ := h x x' hd
  exact excess_of_component hP hj hb

theorem cor_component_excess_columns {P : Table A B} (hP : IsLaw P) {j : Finset (A × B)}
    (hj : j ∈ components P) {y y' : B}
    (hd : ∀ x, ¬ (0 < componentLaw P j (x, y) ∧ 0 < componentLaw P j (x, y'))) :
    componentEntropy P + componentWeight P j *
      (((∑ x, componentLaw P j (x, y)) * ∑ x, componentLaw P j (x, y')) ^ 2 / 6) ≤ T P := by
  have hQ := component_isLaw hP hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := thm_component_criterion _ hQ
  obtain ⟨hb, -⟩ := h y y' hd
  rw [B0185.T_transpose _ hQ] at hb
  exact excess_of_component hP hj hb

theorem cor_all_powers {P : Table A B} (hP : IsLaw P) (he : E P + T P = M P) {n : ℕ}
    (hn : 0 < n) :
    T (power P n) = n * componentEntropy P ∧ T (power P n) = n * T P ∧ Tinf P = T P := by
  obtain ⟨h1, h2, -, h4, -⟩ := thm_component_criterion P hP
  refine ⟨h4 he n hn, ?_, (h2.mp he).trans (h1.mp he).symm⟩
  rw [h4 he n hn, ← h1.mp he]

theorem cor_greatest_margin {P : Table A B} (hP : IsLaw P) (hlt : M P < E P + T P) :
    UniformUncertaintyGap P ∧ 0 < E P + Tinf P - M P ∧
      IsGreatest {δ : ℝ | 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ r : Extension (power P n),
        (n : ℝ) * (M P - E P + δ) ≤ r.costT} (E P + Tinf P - M P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := thm_component_criterion P hP
  have hg := h hlt
  exact ⟨(uniform_gap_iff_strict hP).mpr hlt, hg.1.1, hg⟩

end P0064Covering
