module

public import P0049.Theorems

@[expose] public section

namespace P0049

open B0155 Matrix Finset SimpleGraph

noncomputable section

theorem worstCaseDistance_eq_zero_of_card_one {S : Type} [Fintype S] [DecidableEq S]
    (hS : Fintype.card S = 1) (q : S → S → ℝ) (t : ℝ) :
    worstCaseDistance (generator q) t = 0 := by
  refine le_antisymm (worstCaseDistance_le le_rfl fun x => ?_) (worstCaseDistance_nonneg _ _)
  obtain ⟨y, hy⟩ := Fintype.card_eq_one_iff.1 hS
  have hu : (Finset.univ : Finset S) = {y} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun z _ => hy z⟩
  have hrow := sum_transitionMatrix_row q t x
  rw [hu, Finset.sum_singleton] at hrow
  unfold totalVariation
  rw [hu, Finset.sum_singleton, hrow, hS]
  norm_num

theorem mixingTime_eq_zero_of_card_one {S : Type} [Fintype S] [DecidableEq S]
    (hS : Fintype.card S = 1) (q : S → S → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    mixingTime (generator q) ε = 0 :=
  le_antisymm (mixingTime_le le_rfl (by rw [worstCaseDistance_eq_zero_of_card_one hS]; exact hε))
    (mixingTime_nonneg _ _)

theorem card_embedding_fin_one : Fintype.card (Fin 1 ↪ Fin 1) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨Function.Embedding.refl _, fun _ =>
    Function.Embedding.ext fun _ => Subsingleton.elim _ _⟩

theorem card_fun_fin_one : Fintype.card (Fin 1 → Fin 1) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨fun _ => 0, fun _ => Subsingleton.elim _ _⟩

theorem cor_singleton : ∀ G : SimpleGraph (Fin 1),
    (∀ t : ℝ, worstCaseDistance (generator (interchangeRates 1 (unitRates G))) t = 0 ∧
      worstCaseDistance (generator (independentWalksRates 1 (unitRates G))) t = 0) ∧
    ∀ ε : ℝ, 0 ≤ ε → mixingTime (generator (interchangeRates 1 (unitRates G))) ε = 0 ∧
      mixingTime (generator (independentWalksRates 1 (unitRates G))) ε = 0 :=
  fun _ => ⟨fun t => ⟨worstCaseDistance_eq_zero_of_card_one card_embedding_fin_one _ t,
    worstCaseDistance_eq_zero_of_card_one card_fun_fin_one _ t⟩,
    fun _ hε => ⟨mixingTime_eq_zero_of_card_one card_embedding_fin_one _ hε,
      mixingTime_eq_zero_of_card_one card_fun_fin_one _ hε⟩⟩

theorem cor_minimal_order :
    IsLeast {n : ℕ | 0 < n ∧ ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ t : ℝ, 0 ≤ t ∧
      worstCaseDistance (generator (independentWalksRates n (unitRates G))) t <
        worstCaseDistance (generator (interchangeRates n (unitRates G))) t} 4 ∧
    IsLeast {n : ℕ | 0 < n ∧ ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      mixingTime (generator (independentWalksRates n (unitRates G))) ε <
        mixingTime (generator (interchangeRates n (unitRates G))) ε} 4 := by
  refine ⟨⟨⟨by norm_num, cycleGraph 4, connected_cycleGraph_add_one, Real.log 10 / 2,
    half_log_nonneg (by norm_num), thm_cycle_tail _ le_rfl⟩, ?_⟩,
    ⟨⟨by norm_num, cycleGraph 4, connected_cycleGraph_add_one, 1 / 10, by norm_num, by norm_num,
      thm_cycle_mixing _ (by norm_num) (by norm_num)⟩, ?_⟩⟩
  · rintro n ⟨hn0, G, hG, t, ht, hlt⟩
    by_contra h
    have hn4 : n < 4 := by omega
    interval_cases n
    · obtain ⟨h1, h2⟩ := (cor_singleton G).1 t
      rw [h1, h2] at hlt
      exact lt_irrefl _ hlt
    · exact lt_asymm hlt ((thm_small 2 le_rfl (by norm_num) G hG).1 t ht)
    · exact lt_asymm hlt ((thm_small 3 (by norm_num) le_rfl G hG).1 t ht)
  · rintro n ⟨hn0, G, hG, ε, hε, hε1, hlt⟩
    by_contra h
    have hn4 : n < 4 := by omega
    interval_cases n
    · obtain ⟨h1, h2⟩ := (cor_singleton G).2 ε hε.le
      rw [h1, h2] at hlt
      exact lt_irrefl _ hlt
    · exact absurd ((thm_small 2 le_rfl (by norm_num) G hG).2 ε hε hε1) (not_le.2 hlt)
    · exact absurd ((thm_small 3 (by norm_num) le_rfl G hG).2 ε hε hε1) (not_le.2 hlt)

end

end P0049
