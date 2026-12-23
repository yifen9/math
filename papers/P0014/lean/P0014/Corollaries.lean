module

public import P0014.Theorems

public section

namespace P0014

open B0047 B0047.Statements

theorem cor_grouping_mincut (φ : Site5 → Party5) :
    IsMinCutTable fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S) := by
  have key : ∀ x y : Site5, x.idx < y.idx → φ x = φ y →
      IsMinCutTable fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S) := by
    intro x y hlt he
    have hpb := (merged_isMinCutTable x y hlt).pullback fun k => φ (mergeRep y k)
    convert hpb using 2 with S
    simp only [merged]
    refine congrArg bulk5 ?_
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mergeRep_mergeMap x y v hlt]
    split_ifs with hv
    · rw [hv, he]
    · exact Iff.rfl
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by decide)
  rcases lt_trichotomy x.idx y.idx with h | h | h
  · exact key x y h he
  · exact absurd (Site5.idx_injective h) hxy
  · exact key y x h he.symm

theorem norm_sq_codeState {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q]
    (P : (κ → Fin q) → Prop) [DecidablePred P] (α : ℝ) :
    ∑ x, ‖codeState P α x‖ ^ 2 = α ^ 2 * (Finset.univ.filter P).card := by
  have h : ∀ x, ‖codeState P α x‖ ^ 2 = α ^ 2 * (if P x then 1 else 0) := by
    intro x
    unfold codeState
    split_ifs <;> simp
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_boole]

theorem norm_state5 : ∑ x, ‖state5 x‖ ^ 2 = 1 := by
  rw [state5_eq, norm_sq_codeState, N5_card, Nat.cast_pow, Nat.cast_ofNat]
  exact α5_sq

theorem norm_state4 : ∑ x, ‖state4 x‖ ^ 2 = 1 := by
  rw [state4_eq, norm_sq_codeState, N4_card, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_sqrt_two_pow_sq 8

theorem norm_stateBdy : ∑ x, ‖stateBdy x‖ ^ 2 = 1 := by
  rw [stateBdy_eq, norm_sq_codeState, NBdy_card, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_sqrt_two_pow_sq 32

theorem weight5_symm (u v : Site5 ⊕ Party5) : weight5 u v = weight5 v u := by
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [weight5, Party5.site]

theorem weight5_nonneg (u v : Site5 ⊕ Party5) : 0 ≤ weight5 u v := by
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [weight5, Party5.site]

theorem weight4_symm (u v : Site4 ⊕ Party4) : weight4 u v = weight4 v u := by
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [weight4, Party4.site]

theorem weight4_nonneg (u v : Site4 ⊕ Party4) : 0 ≤ weight4 u v := by
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [weight4, Party4.site]

theorem cor_five_exists :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (κ : Type) (_ : Fintype κ)
      (_ : DecidableEq κ) (q : ℕ) (p : κ → V) (ψ : (κ → Fin q) → ℂ) (h : Finset V → ℝ)
      (w : V ⊕ Party5 → V ⊕ Party5 → ℝ),
      1 < q ∧ ∑ x, ‖ψ x‖ ^ 2 = 1 ∧
      (∀ U, h U = entropy (Finset.univ.filter fun r => p r ∈ U) ψ / Real.log q) ∧
      (∀ u v, w u v = w v u) ∧ (∀ u v, 0 ≤ w u v) ∧
      (∀ φ : V → Party5, SatisfiesHolographicEntropyInequalities
        fun S => h (Finset.univ.filter fun v => φ v ∈ S)) ∧
      ∃ F : (Finset Party5 → ℝ) → ℝ, IsHolographicEntropyInequality F ∧
        F (minGeneralizedEntropy w h) < 0 := by
  refine ⟨Site5, inferInstance, inferInstance, Fin 19 × Fin 4, inferInstance, inferInstance, 3,
    fun r => place5 r.1 r.2, state5, bulk5, weight5, by norm_num, norm_state5,
    fun U => by rw [bulk5, Nat.cast_ofNat], weight5_symm, weight5_nonneg, thm_five.1,
    fun t => ineq5Left t - ineq5Right t, thm_five.2.1, ?_⟩
  show ineq5Left boundary5 - ineq5Right boundary5 < 0
  rw [thm_five.2.2.1, thm_five.2.2.2]
  norm_num

theorem cor_four_exists :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (κ : Type) (_ : Fintype κ)
      (_ : DecidableEq κ) (q : ℕ) (p : κ → V) (ψ : (κ → Fin q) → ℂ) (h : Finset V → ℝ)
      (w : V ⊕ Party4 → V ⊕ Party4 → ℝ) (F : (Finset Party4 → ℝ) → ℝ),
      1 < q ∧ ∑ x, ‖ψ x‖ ^ 2 = 1 ∧
      (∀ U, h U = entropy (Finset.univ.filter fun r => p r ∈ U) ψ / Real.log q) ∧
      (∀ u v, w u v = w v u) ∧ (∀ u v, 0 ≤ w u v) ∧ IsHolographicEntropyInequality F ∧
      (∀ φ : V → Party4, 0 ≤ F fun S => h (Finset.univ.filter fun v => φ v ∈ S)) ∧
      F (minGeneralizedEntropy w h) < 0 := by
  refine ⟨Site4, inferInstance, inferInstance, (Fin 5 × Fin 5) ⊕ (Fin 3 × Fin 3), inferInstance,
    inferInstance, 2, place4, state4, bulk4, weight4, ineq4, by norm_num, norm_state4,
    fun U => by rw [bulk4, Nat.cast_ofNat], weight4_symm, weight4_nonneg, thm_four.1,
    thm_four.2.1, ?_⟩
  show ineq4 boundary4 < 0
  rw [thm_four.2.2.1]
  norm_num

theorem cor_five_gap : ineq5Right boundary5 - ineq5Left boundary5 = 2 / 5 := by
  rw [thm_five.2.2.1, thm_five.2.2.2]
  norm_num

theorem cor_four_strict : ineq4 boundary4 < 0 := by
  rw [thm_four.2.2.1]
  norm_num

end P0014
