module

public import P0017.BravermanHe

public section

namespace P0017

open B0073 B0073.BravermanHe

noncomputable def bhPotential (P L v : ℕ) : ℝ :=
  if v = P then 0 else if v = L then 5 else if v < 91 then (if (v, L) ∈ incidences then 4 else 2)
  else (if (P, v) ∈ incidences then 1 else 3)

theorem bhPotential_terminals {P L : ℕ} (h : P < L) :
    bhPotential P L L - bhPotential P L P = 5 := by
  unfold bhPotential
  split_ifs <;> first | omega | norm_num

theorem bhPotential_edge {P L q M : ℕ} (hs : (P, L) ∈ incidences) (he : (q, M) ∈ incidences)
    (hne : (q, M) ≠ (P, L)) : |bhPotential P L q - bhPotential P L M| ≤ 1 := by
  have hP : P < 91 := (mem_incidences.1 hs).1
  have hL : 91 ≤ L := (mem_incidences.1 hs).2.1
  have hq : q < 91 := (mem_incidences.1 he).1
  have hM : 91 ≤ M := (mem_incidences.1 he).2.1
  have hA : q = P → (P, M) ∈ incidences := fun h => by
    rw [← h]
    exact he
  have hB : M = L → (q, L) ∈ incidences := fun h => by
    rw [← h]
    exact he
  have hC : (q, L) ∈ incidences → (P, M) ∈ incidences → q = P ∨ M = L := by
    intro h1 h2
    by_contra hcon
    obtain ⟨hqP, hML⟩ := not_or.1 hcon
    have hLM : L - 91 ≠ M - 91 := by omega
    exact no_four_cycle P hP q hq (Ne.symm hqP) (L - 91) (mem_neighbors hs).2.2.2 (M - 91)
      (mem_neighbors h2).2.2.2 hLM (mem_neighbors h1).2.2.2 (mem_neighbors he).2.2.2
  have hD : q = P → M ≠ L := fun h1 h2 => hne (by rw [h1, h2])
  unfold bhPotential
  split_ifs <;> first | omega | (exfalso; tauto) | norm_num

noncomputable def bhSessionPotential (i : BravermanHe.network.S) (v : Fin 182) : ℝ :=
  if Fin.val (n := 182) (BravermanHe.network.src i) < 91 then
    bhPotential (incidenceOf (.inr i)).1 (incidenceOf (.inr i)).2 v.val
  else 5 - bhPotential (incidenceOf (.inr i)).1 (incidenceOf (.inr i)).2 v.val

theorem bhSessionPotential_terminals (i : BravermanHe.network.S) :
    bhSessionPotential i (BravermanHe.network.snk i) -
      bhSessionPotential i (BravermanHe.network.src i) = 5 := by
  have hj : Joins BravermanHe.network.augmentedEnds (.inr i) (BravermanHe.network.src i)
      (BravermanHe.network.snk i) := Or.inl rfl
  have hinc := incidenceOf_eq_of_joins hj
  have hmem := mem_incidences.1 (incidenceOf_mem (.inr i))
  have hlt : (incidenceOf (.inr i)).1 < (incidenceOf (.inr i)).2 :=
    lt_of_lt_of_le hmem.1 hmem.2.1
  have ht := bhPotential_terminals hlt
  unfold bhSessionPotential
  by_cases hs : Fin.val (n := 182) (BravermanHe.network.src i) < 91
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hinc
    have h1 : (incidenceOf (.inr i)).1 = Fin.val (n := 182) (BravermanHe.network.src i) := by
      rw [hinc]
    have h2 : (incidenceOf (.inr i)).2 = Fin.val (n := 182) (BravermanHe.network.snk i) := by
      rw [hinc]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    rw [h1, h2] at ht ⊢
    exact ht
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at hinc
    have h1 : (incidenceOf (.inr i)).1 = Fin.val (n := 182) (BravermanHe.network.snk i) := by
      rw [hinc]
    have h2 : (incidenceOf (.inr i)).2 = Fin.val (n := 182) (BravermanHe.network.src i) := by
      rw [hinc]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]
    rw [h1, h2] at ht ⊢
    linarith

theorem bhSessionPotential_edge (i : BravermanHe.network.S) (e : BravermanHe.network.E) :
    |bhSessionPotential i (BravermanHe.network.ends e).1 -
      bhSessionPotential i (BravermanHe.network.ends e).2| ≤ 1 := by
  have hs := incidenceOf_mem (.inr i)
  have hje : Joins BravermanHe.network.augmentedEnds (.inl e) (BravermanHe.network.ends e).1
      (BravermanHe.network.ends e).2 := Or.inl rfl
  have hinc := incidenceOf_eq_of_joins hje
  have hmem := incidenceOf_mem (.inl e)
  have hne : incidenceOf (.inl e) ≠ incidenceOf (.inr i) := fun h =>
    Sum.inl_ne_inr (incidenceOf_injective h)
  have key : ∀ q M, incidenceOf (.inl e) = (q, M) →
      |bhPotential (incidenceOf (.inr i)).1 (incidenceOf (.inr i)).2 q -
        bhPotential (incidenceOf (.inr i)).1 (incidenceOf (.inr i)).2 M| ≤ 1 := by
    intro q M h
    refine bhPotential_edge (P := (incidenceOf (.inr i)).1) (L := (incidenceOf (.inr i)).2) hs
      ?_ ?_
    · rw [← h]
      exact hmem
    · rw [← h]
      exact hne
  have habs : ∀ a b : ℝ, |a - b| ≤ 1 → |(5 - a) - (5 - b)| ≤ 1 := fun a b h => by
    rw [show (5 - a) - (5 - b) = b - a by ring, abs_sub_comm]
    exact h
  unfold bhSessionPotential
  by_cases hx : Fin.val (n := 182) (BravermanHe.network.ends e).1 < 91
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)] at hinc
    have h := key _ _ hinc
    split_ifs
    · exact h
    · exact habs _ _ h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)] at hinc
    have h := key _ _ hinc
    rw [abs_sub_comm] at h
    split_ifs
    · exact h
    · exact habs _ _ h

theorem cor_braverman_he_flow : BravermanHe.network.fractionalFlowRate ≤ 147 / 157 := by
  unfold Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ?_
  have key := BravermanHe.network.flow_weak_duality_of_nonneg hf (fun _ => 1)
    (fun _ => zero_le_one) bhSessionPotential bhSessionPotential_edge
  have hsum : ∑ i : BravermanHe.network.S, (bhSessionPotential i (BravermanHe.network.snk i) -
      bhSessionPotential i (BravermanHe.network.src i)) = 785 := by
    rw [Finset.sum_congr rfl fun i _ => bhSessionPotential_terminals i, Finset.sum_const,
      Finset.card_univ, card_sessions]
    norm_num
  have hcap : ∑ e : BravermanHe.network.E, (1 : ℝ) * (BravermanHe.network.cap e : ℝ) = 735 := by
    simp only [one_mul]
    rw [← Nat.cast_sum, cor_braverman_he_cap_sum]
    norm_num
  have h1 : r * 785 ≤ 735 := by
    calc r * 785 = r * ∑ i : BravermanHe.network.S,
          (bhSessionPotential i (BravermanHe.network.snk i) -
            bhSessionPotential i (BravermanHe.network.src i)) := by rw [hsum]
      _ ≤ ∑ e : BravermanHe.network.E, (1 : ℝ) * (BravermanHe.network.cap e : ℝ) := key
      _ = 735 := hcap
  have hr : r ≤ 147 / 157 := by linarith
  calc ENNReal.ofReal r ≤ ENNReal.ofReal (147 / 157) := ENNReal.ofReal_le_ofReal hr
    _ = 147 / 157 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp

end P0017
