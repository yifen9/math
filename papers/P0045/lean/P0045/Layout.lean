module

public import P0045.Theorems

@[expose] public section

namespace P0045

open B0113 Finset

theorem residual_ball {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r : ℕ} {f : Word Ω → Bool}
    (G : Finset Ω) (V : Finset Ω) (w : G → Bool)
    (hdep : B0113.DependsOn (fun x => f (override G w x)) V) {z : Word Ω} {b : Bool}
    (hz : ∀ x, distOff G x z ≤ r → f x = b) (y : Word Ω)
    (hy : (V.filter fun i => y i ≠ z i).card ≤ r) : f (override G w y) = b := by
  have e : f (override G w y) = f (override G w fun i => if i ∈ V then y i else z i) :=
    hdep _ _ fun i hi => by simp [hi]
  rw [e]
  refine hz _ (le_trans
    (distOff_le_card (T := V.filter fun i => y i ≠ z i) fun i hiG hne => ?_) hy)
  rw [override_of_notMem _ _ hiG] at hne
  by_cases hi : i ∈ V
  · simp only [hi, ↓reduceIte] at hne
    exact mem_filter.2 ⟨hi, hne⟩
  · simp [hi] at hne

theorem cor_signed_majority {Ω : Type} [Fintype Ω] [DecidableEq Ω] {h r : ℕ} (hh : 0 < h)
    {f : Word Ω → Bool} (hrob : Robust f h r) (G : Finset Ω) (V : (G → Bool) → Finset Ω)
    (hwidth : ∀ w, G.card + (V w).card ≤ h + 2 * r + 1)
    (hdep : ∀ w, B0113.DependsOn (fun x => f (override G w x)) (V w)) :
    ∃ σ : Word Ω, ∀ x : Word Ω,
      f x = majority (V fun i => x i) r fun i => xor (x i) (σ i) := by
  obtain ⟨hG, hV, -⟩ := two_batch_layout hh hrob G V hwidth hdep
  obtain ⟨z0, hz0⟩ := hrob G hG.le false
  obtain ⟨z1, hz1⟩ := hrob G hG.le true
  refine ⟨z0, fun x => ?_⟩
  set w : G → Bool := fun i => x i
  have hx : override G w x = x := override_eq_self fun i hi => rfl
  have hcard : (V w).card = 2 * r + 1 := (hV w).1
  have anti : ∀ i ∈ V w, z1 i = !z0 i := by
    by_contra hne
    push Not at hne
    obtain ⟨j, hj, hjz⟩ := hne
    set D := (V w).filter fun i => z0 i ≠ z1 i
    have hjD : j ∉ D := by
      simp only [D, mem_filter, not_and, not_not]
      intro _
      revert hjz
      cases z0 j <;> cases z1 j <;> simp
    have hDlt : D.card < (V w).card :=
      card_lt_card (filter_ssubset.2 ⟨j, hj, fun hne' => hjD (mem_filter.2 ⟨hj, hne'⟩)⟩)
    obtain ⟨A, hAD, hA⟩ := exists_subset_card_eq (min_le_right r D.card)
    let y : Word Ω := fun i => if i ∈ A then z1 i else z0 i
    have hy0 : ((V w).filter fun i => y i ≠ z0 i).card ≤ r := by
      refine le_trans (card_le_card fun i hi => ?_) (hA.le.trans (min_le_left _ _))
      simp only [mem_filter] at hi
      by_contra hiA
      exact hi.2 (by simp [y, hiA])
    have hy1 : ((V w).filter fun i => y i ≠ z1 i).card ≤ r := by
      have hsub : ((V w).filter fun i => y i ≠ z1 i) ⊆ D \ A := by
        intro i hi
        simp only [mem_filter] at hi
        have hiA : i ∉ A := fun hiA => hi.2 (by simp [y, hiA])
        refine mem_sdiff.2 ⟨mem_filter.2 ⟨hi.1, fun he => hi.2 ?_⟩, hiA⟩
        simp [y, hiA, he]
      refine (card_le_card hsub).trans ?_
      rw [card_sdiff_of_subset hAD]
      omega
    have e0 := residual_ball G (V w) w (hdep w) hz0 y hy0
    have e1 := residual_ball G (V w) w (hdep w) hz1 y hy1
    rw [e0] at e1
    exact Bool.false_ne_true e1
  have hmaj : majority (V w) r (fun i => xor (x i) (z0 i)) =
      decide (r < ((V w).filter fun i => x i ≠ z0 i).card) := by
    rw [show ((V w).filter fun i => x i ≠ z0 i) = (V w).filter fun i => xor (x i) (z0 i) = true
      from filter_congr fun i _ => by cases x i <;> cases z0 i <;> simp]
    rfl
  rw [hmaj]
  have hf : f x = f (override G w x) := by rw [hx]
  rw [hf]
  by_cases hc : ((V w).filter fun i => x i ≠ z0 i).card ≤ r
  · rw [residual_ball G (V w) w (hdep w) hz0 x hc]
    exact (decide_eq_false (by omega)).symm
  · have hsplit := card_filter_add_card_filter_not (s := V w) (fun i => x i ≠ z0 i)
    have hc1 : ((V w).filter fun i => x i ≠ z1 i).card ≤ r := by
      have e : ((V w).filter fun i => x i ≠ z1 i) = (V w).filter fun i => ¬(x i ≠ z0 i) :=
        filter_congr fun i hi => by rw [anti i hi]; cases x i <;> cases z0 i <;> simp
      rw [e]
      omega
    rw [residual_ball G (V w) w (hdep w) hz1 x hc1]
    exact (decide_eq_true (by omega)).symm

theorem block_count_le {Ω : Type} [Fintype Ω] [DecidableEq Ω] {V S : Finset Ω} {x z : Word Ω}
    {b : Bool} (hzV : ∀ i ∈ V, z i = b) (hVS : ∀ i ∈ V, i ∉ S) :
    (V.filter fun i => x i ≠ b).card ≤ distOff S x z := by
  unfold distOff
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact ⟨hVS i hi.1, by rw [hzV i hi.1]; exact hi.2⟩

def exampleBlock (c : Bool) : Finset (Fin 7) := if c then {4, 5, 6} else {1, 2, 3}

def exampleReader (x : Word (Fin 7)) : Bool := majority (exampleBlock (x 0)) 1 x

theorem two_batch_example :
    (∀ v ∈ ({1, 2, 3} : Finset (Fin 7)), ∀ (b : Bool) (z : Word (Fin 7)), z 0 = true →
      (∀ j ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)), z j = b) →
        ∀ x, distOff {v} x z ≤ 1 → exampleReader x = b) ∧
    (∀ (b : Bool) (z : Word (Fin 7)), (∀ j ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)), z j = b) →
        ∀ x, distOff {0} x z ≤ 1 → exampleReader x = b) := by
  have hcard : ∀ c : Bool, (exampleBlock c).card = 2 * 1 + 1 := by decide
  have hsub : ∀ c : Bool, ∀ i ∈ exampleBlock c, i ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) := by
    decide
  have hzero : ∀ c : Bool, ∀ i ∈ exampleBlock c, i ∉ ({0} : Finset (Fin 7)) := by decide
  have hfar : ∀ v ∈ ({1, 2, 3} : Finset (Fin 7)), ∀ i ∈ exampleBlock true,
      i ∉ ({v} : Finset (Fin 7)) := by decide
  have hv0 : ∀ v ∈ ({1, 2, 3} : Finset (Fin 7)), (0 : Fin 7) ∉ ({v} : Finset (Fin 7)) := by decide
  refine ⟨fun v hv b z hz0 hz x hx => ?_, fun b z hz x hx => ?_⟩
  · unfold exampleReader
    cases hx0 : x 0
    · apply majority_eq (hcard false)
      set A := (exampleBlock false).filter fun i => x i ≠ b
      have h0A : (0 : Fin 7) ∉ A.erase v := fun h0 =>
        hzero false 0 (mem_filter.1 (mem_of_mem_erase h0)).1 (mem_singleton_self 0)
      have hA : (insert 0 (A.erase v)).card ≤ distOff {v} x z := by
        unfold distOff
        apply card_le_card
        intro i hi
        simp only [mem_filter, mem_univ, true_and]
        rcases mem_insert.1 hi with rfl | hi'
        · exact ⟨hv0 v hv, by rw [hx0, hz0]; decide⟩
        · obtain ⟨hiv, hiA⟩ := mem_erase.1 hi'
          obtain ⟨hiV, hxb⟩ := mem_filter.1 hiA
          exact ⟨by simpa using hiv, by rw [hz i (hsub false i hiV)]; exact hxb⟩
      rw [card_insert_of_notMem h0A] at hA
      have := pred_card_le_card_erase (s := A) (a := v)
      omega
    · exact majority_eq (hcard true)
        ((block_count_le (fun i hi => hz i (hsub true i hi)) (hfar v hv)).trans hx)
  · unfold exampleReader
    exact majority_eq (hcard _)
      ((block_count_le (fun i hi => hz i (hsub _ i hi)) (hzero _)).trans hx)

end P0045
