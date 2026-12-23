module

public import P0014.Theorems

@[expose] public section

namespace P0014

open B0047 B0047.Statements

section MinCut

variable {L : Type} [Fintype L] [DecidableEq L]

theorem lem_cutWeight_compl {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ u v, w u v = w v u) (W : Finset V) : cutWeight w Wᶜ = cutWeight w W := by
  simp only [cutWeight, compl_compl]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hw v u)

theorem lem_mincut_compl_le {t : Finset L → ℝ} (ht : IsMinCutTable t) (S : Finset L) :
    t Sᶜ ≤ t S := by
  obtain ⟨G, hG⟩ := ht
  obtain ⟨⟨W, hW, hWc⟩, -⟩ := hG S
  refine (hG Sᶜ).2 ⟨Wᶜ, fun a => ?_, ?_⟩
  · rw [Finset.mem_compl, Finset.mem_compl, hW]
  · rw [lem_cutWeight_compl G.w G.symm, hWc]

theorem cor_mincut_basic {t : Finset L → ℝ} (ht : IsMinCutTable t) :
    t ∅ = 0 ∧ t Finset.univ = 0 ∧ ∀ S : Finset L, t Sᶜ = t S := by
  have hc : ∀ S : Finset L, t Sᶜ = t S := by
    intro S
    have h := lem_mincut_compl_le ht Sᶜ
    rw [compl_compl] at h
    exact le_antisymm (lem_mincut_compl_le ht S) h
  have he : t ∅ = 0 := by
    obtain ⟨G, hG⟩ := ht
    obtain ⟨⟨W, -, hWc⟩, hlow⟩ := hG ∅
    refine le_antisymm (hlow ⟨∅, fun a => by simp, by simp [cutWeight]⟩) ?_
    rw [← hWc]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => G.nonneg _ _
  refine ⟨he, ?_, hc⟩
  rw [← Finset.compl_empty, hc, he]

end MinCut

def ineq7LeftSets : Fin 7 → Finset Site5 :=
  ![{.a, .b, .c}, {.a, .b, .d}, {.a, .b, .e}, {.a, .c, .d}, {.a, .d, .e, .g}, {.b, .c, .e},
    {.b, .d, .e, .g}]

def ineq7RightSets : Fin 9 → Finset Site5 :=
  ![{.a, .b}, {.a, .c}, {.a, .d}, {.b, .c}, {.b, .e}, {.d, .e, .g}, {.a, .b, .c, .d},
    {.a, .b, .c, .e}, {.a, .b, .d, .e, .g}]

def ineq7Left (t : Finset Site5 → ℝ) : ℝ :=
  2 * t {.a, .b, .c} + t {.a, .b, .d} + t {.a, .b, .e} + t {.a, .c, .d} + t {.a, .d, .e, .g} +
    t {.b, .c, .e} + t {.b, .d, .e, .g}

def ineq7Right (t : Finset Site5 → ℝ) : ℝ :=
  t {.a, .b} + t {.a, .c} + t {.a, .d} + t {.b, .c} + t {.b, .e} + t {.d, .e, .g} +
    t {.a, .b, .c, .d} + t {.a, .b, .c, .e} + t {.a, .b, .d, .e, .g}

theorem lem_ineq7_boundary : ∀ p : Site5, ∀ j : Fin 9,
    (ineq5Contraction.getD (enc fun i => decide (p ∈ ineq7LeftSets i)) 0).testBit j =
      decide (p ∈ ineq7RightSets j) := by
  decide +kernel

theorem cor_isHEI_ineq7 : IsHolographicEntropyInequality fun t => ineq7Left t - ineq7Right t := by
  refine ⟨⟨fun s t => ?_, fun c t => ?_⟩, fun t ht => ?_⟩
  · simp only [ineq7Left, ineq7Right, Pi.add_apply]
    ring
  · simp only [ineq7Left, ineq7Right, Pi.smul_apply, smul_eq_mul]
    ring
  · have h := le_of_contraction_bits ineq7LeftSets ineq7RightSets ineq5LeftCoeff (fun _ => 1)
      (fun m => ineq5Contraction.getD m 0) lem_ineq7_boundary ineq5Contraction_contracts ht
    simp [Fin.sum_univ_succ, ineq7LeftSets, ineq7RightSets, ineq5LeftCoeff] at h
    simp only [ineq7Left, ineq7Right]
    linarith

theorem lem_h5_ineq7 :
    2 * h5Nat {.a, .b, .c} + h5Nat {.a, .b, .d} + h5Nat {.a, .b, .e} + h5Nat {.a, .c, .d} +
        h5Nat {.a, .d, .e, .g} + h5Nat {.b, .c, .e} + h5Nat {.b, .d, .e, .g} = 194 ∧
      h5Nat {.a, .b} + h5Nat {.a, .c} + h5Nat {.a, .d} + h5Nat {.b, .c} + h5Nat {.b, .e} +
        h5Nat {.d, .e, .g} + h5Nat {.a, .b, .c, .d} + h5Nat {.a, .b, .c, .e} +
        h5Nat {.a, .b, .d, .e, .g} = 195 := by
  decide +kernel

theorem cor_ineq7Left_bulk5 : ineq7Left bulk5 = 194 := by
  simp only [ineq7Left, bulk5_eq]
  exact_mod_cast lem_h5_ineq7.1

theorem cor_ineq7Right_bulk5 : ineq7Right bulk5 = 195 := by
  simp only [ineq7Right, bulk5_eq]
  exact_mod_cast lem_h5_ineq7.2

theorem cor_seven_site :
    IsHolographicEntropyInequality (fun t => ineq7Left t - ineq7Right t) ∧
      ineq7Left bulk5 = 194 ∧ ineq7Right bulk5 = 195 ∧
      ¬ SatisfiesHolographicEntropyInequalities bulk5 := by
  refine ⟨cor_isHEI_ineq7, cor_ineq7Left_bulk5, cor_ineq7Right_bulk5, fun h => ?_⟩
  have h' : 0 ≤ ineq7Left bulk5 - ineq7Right bulk5 := h _ cor_isHEI_ineq7
  rw [cor_ineq7Left_bulk5, cor_ineq7Right_bulk5] at h'
  norm_num at h'

theorem lem_b5_two_choice : ∀ S : Finset Party5, S.card ≤ 6 ∧
    b5 S = min (10 * h5Nat (S.image Party5.site) + S.card)
      (10 * h5Nat (insert Site5.g (S.image Party5.site)) + (6 - S.card)) := by
  decide +kernel

theorem cor_boundary5_two_choice (S : Finset Party5) :
    boundary5 S = min (bulk5 (S.image Party5.site) + S.card / 10)
      (bulk5 (insert Site5.g (S.image Party5.site)) + (6 - S.card) / 10) := by
  have hn := lem_b5_two_choice S
  rw [boundary5_eq, hn.2, Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 10),
    bulk5_eq, bulk5_eq]
  push_cast [Nat.cast_sub hn.1]
  congr 1 <;> ring

end P0014
