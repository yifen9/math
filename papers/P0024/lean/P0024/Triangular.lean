module

public import P0024.Avg

@[expose] public section

namespace P0024

open Finset Matrix B0034.Statements B0061.Statements B0061

universe u

variable {K : Type u} [Field K]

def onesSet {k : ℕ} (x : Fin (2 ^ k)) : Finset (Fin k) :=
  univ.filter fun l => finFunctionFinEquiv.symm x l = 1

def ofOnesSet {k : ℕ} (S : Finset (Fin k)) : Fin (2 ^ k) :=
  finFunctionFinEquiv fun l => if l ∈ S then 1 else 0

def onesCount {k : ℕ} (x : Fin (2 ^ k)) : ℕ := (onesSet x).card

theorem mem_onesSet {k : ℕ} {x : Fin (2 ^ k)} {l : Fin k} :
    l ∈ onesSet x ↔ finFunctionFinEquiv.symm x l = 1 := by
  rw [onesSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ l, h⟩⟩

theorem onesSet_ofOnesSet {k : ℕ} (S : Finset (Fin k)) : onesSet (ofOnesSet S) = S := by
  ext l
  rw [mem_onesSet, ofOnesSet, Equiv.symm_apply_apply]
  show (if l ∈ S then (1 : Fin 2) else 0) = 1 ↔ l ∈ S
  by_cases hl : l ∈ S
  · rw [ite_eq_left hl]
    exact ⟨fun _ => hl, fun _ => rfl⟩
  · rw [ite_eq_right hl]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h hl⟩

theorem ofOnesSet_onesSet {k : ℕ} (x : Fin (2 ^ k)) : ofOnesSet (onesSet x) = x := by
  apply finFunctionFinEquiv.symm.injective
  rw [ofOnesSet, Equiv.symm_apply_apply]
  funext l
  show (if l ∈ onesSet x then (1 : Fin 2) else 0) = finFunctionFinEquiv.symm x l
  have h0 : ∀ j : Fin 2, j ≠ 1 → j = 0 := by decide
  by_cases hl : finFunctionFinEquiv.symm x l = 1
  · rw [ite_eq_left (mem_onesSet.mpr hl), hl]
  · rw [ite_eq_right (fun h => hl (mem_onesSet.mp h)), h0 _ hl]

theorem card_onesCount_eq (k m : ℕ) :
    (univ.filter fun x : Fin (2 ^ k) => onesCount x = m).card = k.choose m := by
  have h : (univ.filter fun x : Fin (2 ^ k) => onesCount x = m).card =
      (powersetCard m (univ : Finset (Fin k))).card := by
    refine Finset.card_nbij' onesSet ofOnesSet ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx.2⟩
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [onesCount, onesSet_ofOnesSet]
      exact hS.2
    · intro x _
      exact ofOnesSet_onesSet x
    · intro S _
      exact onesSet_ofOnesSet S
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem tri_support {k : ℕ} {x y : Fin (2 ^ k)} (h : kronPow !![(1 : K), 1; 0, 1] k x y ≠ 0)
    (l : Fin k) (hl : finFunctionFinEquiv.symm x l = 1) : finFunctionFinEquiv.symm y l = 1 := by
  by_contra hy
  apply h
  show ∏ l' : Fin k, !![(1 : K), 1; 0, 1] (finFunctionFinEquiv.symm x l')
    (finFunctionFinEquiv.symm y l') = 0
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  have h0 : ∀ j : Fin 2, j ≠ 1 → j = 0 := by decide
  rw [hl, h0 _ hy]
  simp

theorem onesCount_le_of_sub {k : ℕ} {x y : Fin (2 ^ k)}
    (h : ∀ l, finFunctionFinEquiv.symm x l = 1 → finFunctionFinEquiv.symm y l = 1) :
    onesCount x ≤ onesCount y :=
  Finset.card_le_card fun l hl => mem_onesSet.mpr (h l (mem_onesSet.mp hl))

theorem eq_of_sub_of_onesCount_eq {k : ℕ} {x y : Fin (2 ^ k)}
    (h : ∀ l, finFunctionFinEquiv.symm x l = 1 → finFunctionFinEquiv.symm y l = 1)
    (hw : onesCount x = onesCount y) : x = y := by
  have hs : onesSet x = onesSet y :=
    Finset.eq_of_subset_of_card_le (fun l hl => mem_onesSet.mpr (h l (mem_onesSet.mp hl)))
      hw.symm.le
  calc x = ofOnesSet (onesSet x) := (ofOnesSet_onesSet x).symm
    _ = ofOnesSet (onesSet y) := by rw [hs]
    _ = y := ofOnesSet_onesSet y

theorem subRank_le_of_closed {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (U I J : Finset (Fin n))
    (hU : ∀ x ∈ U, ∀ y, B x y ≠ 0 → y ∈ U) :
    subRank B I J ≤ (I \ U).card + (J ∩ U).card := by
  unfold subRank
  refine ((B0034.rank_le_rows _ ((I \ U).subtype (· ∈ I))).trans (add_le_add
    ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe _))
    (B0034.rank_le_of_zero_cols _ ((J ∩ U).subtype (· ∈ J)) fun j hj i => ?_))).trans_eq ?_
  · have hi : (i.1.1 : Fin n) ∈ U := by
      have h3 := i.2
      rw [Finset.mem_compl, Finset.mem_subtype, Finset.mem_sdiff] at h3
      by_contra h4
      exact h3 ⟨i.1.2, h4⟩
    have hj' : (j.1 : Fin n) ∉ U := fun h4 =>
      hj (Finset.mem_subtype.mpr (Finset.mem_inter.mpr ⟨j.2, h4⟩))
    by_contra hB
    exact hj' (hU _ hi j.1 hB)
  · have e1 : (I \ U).filter (· ∈ I) = I \ U :=
      Finset.filter_true_of_mem fun x hx => (Finset.mem_sdiff.mp hx).1
    have e2 : (J ∩ U).filter (· ∈ J) = J ∩ U :=
      Finset.filter_true_of_mem fun x hx => (Finset.mem_inter.mp hx).1
    rw [Finset.card_subtype, Finset.card_subtype, e1, e2]

theorem card_eq_sum_indicator {n : ℕ} (S : Finset (Fin n)) :
    (S.card : ℝ) = ∑ x, if x ∈ S then (1 : ℝ) else 0 := by
  have h : (univ.filter fun x => x ∈ S) = S := by
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩
  rw [Finset.sum_boole, h]

noncomputable def layerTerm {k : ℕ} (m : ℕ) (x : Fin (2 ^ k)) (I J : Finset (Fin (2 ^ k))) : ℝ :=
  if onesCount x = m then (if x ∈ I then 1 else 0) * (if x ∈ J then 1 else 0)
  else if onesCount x < m then (if x ∈ I then 1 else 0) else (if x ∈ J then 1 else 0)

theorem tri_subRank_le (k m : ℕ) (I J : Finset (Fin (2 ^ k))) :
    (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ) ≤ ∑ x, layerTerm m x I J := by
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin (2 ^ k)),
      U = univ.filter fun x => m < onesCount x ∨ (onesCount x = m ∧ x ∈ I ∧ x ∉ J) := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ U ↔ m < onesCount x ∨ (onesCount x = m ∧ x ∈ I ∧ x ∉ J) := fun x => by
    rw [hU, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩
  have hclosed : ∀ x ∈ U, ∀ y, kronPow !![(1 : K), 1; 0, 1] k x y ≠ 0 → y ∈ U := by
    intro x hx y hxy
    have hsub : ∀ l, finFunctionFinEquiv.symm x l = 1 → finFunctionFinEquiv.symm y l = 1 :=
      fun l hl => tri_support hxy l hl
    have hle := onesCount_le_of_sub hsub
    rw [hmem x] at hx
    rw [hmem y]
    rcases hx with h | ⟨h, hI, hJ⟩
    · exact Or.inl (by omega)
    · by_cases hyx : y = x
      · rw [hyx]
        exact Or.inr ⟨h, hI, hJ⟩
      · have hne : onesCount x ≠ onesCount y := fun he =>
          hyx (eq_of_sub_of_onesCount_eq hsub he).symm
        exact Or.inl (by omega)
  have h1 := subRank_le_of_closed (kronPow !![(1 : K), 1; 0, 1] k) U I J hclosed
  have h2 : (((I \ U).card + (J ∩ U).card : ℕ) : ℝ) = ∑ x, layerTerm m x I J := by
    rw [Nat.cast_add, card_eq_sum_indicator, card_eq_sum_indicator, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold layerTerm
    rcases lt_trichotomy (onesCount x) m with h | h | h
    · have hn : x ∉ U := fun hx => by
        rcases (hmem x).mp hx with h' | ⟨h', -⟩ <;> omega
      have e1 : x ∈ I \ U ↔ x ∈ I := by
        rw [Finset.mem_sdiff]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', hn⟩⟩
      have e2 : x ∉ J ∩ U := fun h' => hn (Finset.mem_inter.mp h').2
      rw [ite_eq_right e2, add_zero, ite_eq_right h.ne, ite_eq_left h]
      exact if_congr e1 rfl rfl
    · have hc : x ∈ U ↔ x ∈ I ∧ x ∉ J := by
        rw [hmem x]
        constructor
        · rintro (h' | ⟨-, h'⟩)
          · omega
          · exact h'
        · intro h'
          exact Or.inr ⟨h, h'⟩
      rw [ite_eq_left h]
      by_cases hI : x ∈ I <;> by_cases hJ : x ∈ J <;> simp [hc, hI, hJ]
    · have hy : x ∈ U := (hmem x).mpr (Or.inl h)
      have e1 : x ∉ I \ U := fun h' => (Finset.mem_sdiff.mp h').2 hy
      have e2 : x ∈ J ∩ U ↔ x ∈ J := by
        rw [Finset.mem_inter]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', hy⟩⟩
      rw [ite_eq_right e1, zero_add, ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le)]
      exact if_congr e2 rfl rfl
  calc (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)
      ≤ (((I \ U).card + (J ∩ U).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∑ x, layerTerm m x I J := h2

theorem bernoulliAvg_layerTerm {k : ℕ} (m : ℕ) (a : ℝ) (x : Fin (2 ^ k)) :
    bernoulliAvg a a (fun I J => layerTerm m x I J) = if onesCount x = m then a * a else a := by
  by_cases h : onesCount x = m
  · simp only [layerTerm, ite_eq_left h]
    exact bernoulliAvg_mem_mul a a x
  · simp only [layerTerm, ite_eq_right h]
    by_cases h' : onesCount x < m
    · simp only [ite_eq_left h']
      exact bernoulliAvg_mem_left a a x
    · simp only [ite_eq_right h']
      exact bernoulliAvg_mem_right a a x

theorem cor_middle_layer (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * (1 - a) * (k.choose (k / 2) : ℝ) ≤
      a * 2 ^ k -
        bernoulliAvg a a (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) := by
  have hmean : bernoulliAvg a a
      (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) ≤
        a * 2 ^ k - a * (1 - a) * (k.choose (k / 2) : ℝ) := by
    calc bernoulliAvg a a (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ))
        ≤ bernoulliAvg a a (fun I J => ∑ x, layerTerm (k / 2) x I J) :=
          bernoulliAvg_mono ha0 ha1 ha0 ha1 fun I J => tri_subRank_le k (k / 2) I J
      _ = ∑ x : Fin (2 ^ k), (if onesCount x = k / 2 then a * a else a) := by
          rw [bernoulliAvg_sum]
          exact Finset.sum_congr rfl fun x _ => bernoulliAvg_layerTerm (k / 2) a x
      _ = a * 2 ^ k - a * (1 - a) * (k.choose (k / 2) : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            card_onesCount_eq]
          have hc := Finset.card_filter_add_card_filter_not
            (s := (univ : Finset (Fin (2 ^ k)))) (fun x => onesCount x = k / 2)
          rw [card_onesCount_eq, Finset.card_univ, Fintype.card_fin] at hc
          have hc' : (((univ.filter fun x : Fin (2 ^ k) => ¬ onesCount x = k / 2).card : ℕ) : ℝ) =
              2 ^ k - (k.choose (k / 2) : ℝ) := by
            rw [eq_sub_iff_add_eq, add_comm]
            exact_mod_cast hc
          rw [hc']
          ring
  linarith

end P0024
