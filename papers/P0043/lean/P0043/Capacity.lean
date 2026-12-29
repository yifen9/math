module

public import P0043.Conflict
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace P0043

open B0114

theorem indepNum_le_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.indepNum ≤ Fintype.card V := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  exact Finset.card_le_univ I

theorem shannonCapacity_term_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) :
    ((strongPow G (k + 1)).indepNum : ℝ) ^ ((1 : ℝ) / (k + 1)) ≤ Fintype.card V := by
  classical
  have h' : ((strongPow G (k + 1)).indepNum : ℝ) ≤ ((Fintype.card V : ℝ)) ^ (k + 1) := by
    have := indepNum_le_card (strongPow G (k + 1))
    rw [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  have hexp : (1 : ℝ) / ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
    push_cast
    exact one_div _
  rw [hexp]
  calc ((strongPow G (k + 1)).indepNum : ℝ) ^ (((k + 1 : ℕ) : ℝ))⁻¹ ≤
        ((Fintype.card V : ℝ) ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow (by positivity) h' (by positivity)
    _ = Fintype.card V := Real.pow_rpow_inv_natCast (by positivity) (by omega)

theorem indepNum_le_indepNum_strongPow_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : G.indepNum ≤ (strongPow G 1).indepNum := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let f : V ↪ (Fin 1 → V) := ⟨fun v _ => v, fun v w hvw => congrFun hvw 0⟩
  have hind : (strongPow G 1).IsIndepSet ((I.map f : Finset (Fin 1 → V)) : Set (Fin 1 → V)) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have hvw : v ≠ w := fun h => hxy (congrArg f h)
    rcases hadj.2 0 with h | h
    · exact hvw h
    · exact hI.isIndepSet hv hw hvw h
  have := hind.card_le_indepNum
  rwa [Finset.card_map, hI.card_eq] at this

theorem indepNum_le_shannonCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (G.indepNum : ℝ) ≤ shannonCapacity G := by
  have hb : BddAbove (Set.range fun k : ℕ =>
      ((strongPow G (k + 1)).indepNum : ℝ) ^ ((1 : ℝ) / (k + 1))) := by
    refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact shannonCapacity_term_le G k
  have h0 : ((strongPow G 1).indepNum : ℝ) ≤ shannonCapacity G := by
    unfold shannonCapacity
    refine le_trans (le_of_eq ?_) (le_ciSup hb 0)
    norm_num
  have h1 : (G.indepNum : ℝ) ≤ (strongPow G 1).indepNum := by
    exact_mod_cast indepNum_le_indepNum_strongPow_one G
  exact h1.trans h0

theorem inv_beta_lt_four {h : ℕ} :
    (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ < 4 := by
  have ha : 0 < Real.arcsin (1 / (h + 1)) := Real.arcsin_pos.mpr (by positivity)
  have hb : 0 < Real.arcsin (1 / (h + 1)) / (2 * Real.pi) := by positivity
  have hpos : (0 : ℝ) < 1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi) := by positivity
  rw [inv_lt_comm₀ hpos (by norm_num)]
  linarith

theorem cor_capacity_lt_lovaszTheta {h : ℕ} (hh : 8 ≤ h) :
    shannonCapacity (conflictGraph (innerProductSign h))ᶜ <
      lovaszTheta (conflictGraph (innerProductSign h))ᶜ := by
  obtain ⟨h1, -, -, -, -, h6⟩ := thm_inner_product h (by omega) (ZMod 2)
  exact h1.trans_lt (h6 hh)

theorem cor_capacity_bounds {h : ℕ} (hh : 1 ≤ h) :
    2 ≤ shannonCapacity (conflictGraph (innerProductSign h))ᶜ ∧
      shannonCapacity (conflictGraph (innerProductSign h))ᶜ ≤
        (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ ∧
      (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ < 4 := by
  obtain ⟨h1, h2, -, h4, -, -⟩ := thm_inner_product h hh (ZMod 2)
  have hα := indepNum_le_shannonCapacity (conflictGraph (innerProductSign h))ᶜ
  rw [h4] at hα
  exact ⟨by exact_mod_cast hα, h1.trans h2, inv_beta_lt_four⟩

end P0043
