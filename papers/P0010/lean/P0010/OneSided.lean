module

public import P0010.Theorems
public import B0050.Verify

public section

namespace P0010

universe u

theorem thm_fixed_a : B0050.Statements.CommutingApproximation.{u} := B0050.R0109

theorem thm_fixed_b : B0050.Statements.InvertibleCommutingApproximation.{u} := B0050.R0110

theorem prop_fixed_unstable : B0050.Statements.OneSidedRankInstability.{u} := B0050.R0111

theorem choose_two_le_choose_three {d q : ℕ} (h : d ≤ q) : (d + 1).choose 2 ≤ (q + 2).choose 3 :=
  calc (d + 1).choose 2 ≤ (d + 1).choose 2 + (d + 1).choose 3 := Nat.le_add_right _ _
    _ = (d + 2).choose 3 := (Nat.choose_succ_succ (d + 1) 2).symm
    _ ≤ (q + 2).choose 3 := Nat.choose_le_choose 3 (by omega)

theorem cor_fixed_bounded (q : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : Type u) [Field F] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
      (minpoly F A).natDegree ≤ q → ((A * B - B * A).rank : ℝ) < δ * n →
      ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧ ((B - B').rank : ℝ) < ε * n ∧
        (IsUnit B → IsUnit B') := by
  refine ⟨ε / ((q + 2).choose 3 + 1), by positivity, fun F _ n A B hq hr => ?_⟩
  have hpos : (0 : ℝ) < (q + 2).choose 3 + 1 := by positivity
  have h2 : ((A * B - B * A).rank : ℝ) * ((q + 2).choose 3 + 1) < ε * n := by
    rwa [div_mul_eq_mul_div, lt_div_iff₀ hpos] at hr
  have h0 : (0 : ℝ) ≤ (A * B - B * A).rank := Nat.cast_nonneg _
  have key : ∀ c : ℕ, c ≤ (q + 2).choose 3 → ∀ B' : Matrix (Fin n) (Fin n) F,
      (B - B').rank ≤ c * (A * B - B * A).rank → ((B - B').rank : ℝ) < ε * n := by
    intro c hc B' h
    have h1 : ((B - B').rank : ℝ) ≤ ((q + 2).choose 3 : ℝ) * (A * B - B * A).rank := by
      exact_mod_cast h.trans (Nat.mul_le_mul_right _ hc)
    linarith
  by_cases hB : IsUnit B
  · obtain ⟨B', hu, hc, h⟩ := thm_fixed_b F n A B hB
    exact ⟨B', hc, key _ (Nat.choose_le_choose 3 (by omega)) B' h, fun _ => hu⟩
  · obtain ⟨B', hc, h⟩ := thm_fixed_a F n A B
    exact ⟨B', hc, key _ (choose_two_le_choose_three hq) B' h, fun h' => absurd h' hB⟩

theorem le_four_mul_choose_minpoly_shiftUnipotent (m : ℕ) (hm : 1 ≤ m) (F : Type u) [Field F] :
    m ≤ 4 * ((minpoly F (B0050.shiftUnipotent m F)).natDegree + 1).choose 2 := by
  let e : Fin (2 * m) ⊕ Fin (2 * m) ≃ Fin (4 * m) := finSumFinEquiv.trans (finCongr (by ring))
  let φ := Matrix.reindexAlgEquiv F F e
  obtain ⟨B', hc, hr⟩ := thm_fixed_a F (4 * m) (φ (B0050.shiftUnipotent m F))
    (φ (B0050.unipotentShift m F))
  have h4 : (φ (B0050.shiftUnipotent m F) * φ (B0050.unipotentShift m F) -
      φ (B0050.unipotentShift m F) * φ (B0050.shiftUnipotent m F)).rank = 4 := by
    rw [← map_mul, ← map_mul, ← map_sub, Matrix.coe_reindexAlgEquiv, Matrix.rank_reindex,
      B0050.blockCommutator_rank m F hm]
  rw [h4, minpoly.algEquiv_eq φ (B0050.shiftUnipotent m F)] at hr
  have hc' : B0050.shiftUnipotent m F * φ.symm B' = φ.symm B' * B0050.shiftUnipotent m F := by
    apply φ.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact hc
  have h1 := B0050.le_rank_sub_of_commute_shiftUnipotent m F _ hc'
  have h2 : (B0050.unipotentShift m F - φ.symm B').rank =
      (φ (B0050.unipotentShift m F) - B').rank := by
    rw [← Matrix.rank_reindex e e, ← Matrix.coe_reindexAlgEquiv F F e, map_sub,
      AlgEquiv.apply_symm_apply]
  rw [h2] at h1
  rw [mul_comm]
  exact h1.trans hr

theorem cor_regimes (F : Type u) [Field F] (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
      ((A * B - B * A).rank : ℝ) < δ * n →
      ∃ A' B' : Matrix (Fin n) (Fin n) F, A' * B' = B' * A' ∧
        ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n) ∧
    ∀ δ : ℝ, 0 < δ → ¬∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
      ((A * B - B * A).rank : ℝ) < δ * n →
      ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧ ((B - B').rank : ℝ) < ε * n := by
  obtain ⟨-, hu⟩ := prop_fixed_unstable.{u}
  refine ⟨?_, fun δ hδ => (hu F ε hε' δ hδ).1⟩
  obtain ⟨δ, hδ, h⟩ := thm_main.{u} ε hε
  refine ⟨δ, hδ, fun n A B hr => ?_⟩
  obtain ⟨A', B', hc, hA, hB, -, -⟩ := h F n A B hr
  exact ⟨A', B', hc, hA, hB⟩

end P0010
