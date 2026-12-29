module

public import P0030.Theorems
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace P0030

open Finset

noncomputable section

def leadEntry (d : ℕ) (x : Fin d → ℤ) (k : Fin d) : ℤ :=
  if ∀ j : Fin d, j < k → x j = 0 then x k else 0

def leadMap (d : ℕ) (x : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.diagonal fun k => (leadEntry d x k : ℚ)

theorem leadMap_zero (d : ℕ) : leadMap d 0 = 0 := by
  ext a b
  simp [leadMap, leadEntry]

theorem leadMap_eq_single (d : ℕ) (x : Fin d → ℤ) (i : Fin d) (hi : x i ≠ 0)
    (hlt : ∀ j : Fin d, j < i → x j = 0) : leadMap d x = Matrix.single i i (x i : ℚ) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai
      simp only [leadMap, Matrix.diagonal_apply_eq, Matrix.single_apply_same]
      rw [leadEntry, ite_eq_left hlt]
    · have h0 : leadEntry d x a = 0 := by
        unfold leadEntry
        split_ifs with h
        · rcases lt_or_gt_of_ne hai with h1 | h1
          · exact hlt a h1
          · exact absurd (h i h1) hi
        · rfl
      simp only [leadMap, Matrix.diagonal_apply_eq, h0, Int.cast_zero]
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hai h.1.symm)]
  · simp only [leadMap, Matrix.diagonal_apply_ne _ hab]
    rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hab (h.1.symm.trans h.2))]

theorem leadEntry_defect (d : ℕ) (x y : Fin d → ℤ) (k l : Fin d) (hkl : k < l)
    (hl : leadEntry d (x + y) l - leadEntry d x l - leadEntry d y l ≠ 0) :
    leadEntry d (x + y) k - leadEntry d x k - leadEntry d y k = 0 := by
  simp only [leadEntry, Pi.add_apply] at hl ⊢
  by_cases hx : ∀ j : Fin d, j < l → x j = 0 <;> by_cases hy : ∀ j : Fin d, j < l → y j = 0
  · have hxy : ∀ j : Fin d, j < l → x j + y j = 0 := fun j hj => by
      rw [hx j hj, hy j hj, add_zero]
    rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy] at hl
    exact (hl (by ring)).elim
  · have h2 : ∀ j : Fin d, j < k → x j = 0 := fun j hj => hx j (hj.trans hkl)
    have h1 : (∀ j : Fin d, j < k → x j + y j = 0) ↔ (∀ j : Fin d, j < k → y j = 0) :=
      ⟨fun h j hj => by linarith [h j hj, h2 j hj], fun h j hj => by linarith [h j hj, h2 j hj]⟩
    rw [ite_eq_left h2, hx k hkl]
    by_cases h3 : ∀ j : Fin d, j < k → y j = 0
    · rw [ite_eq_left (h1.mpr h3), ite_eq_left h3]
      ring
    · rw [ite_eq_right (mt h1.mp h3), ite_eq_right h3]
      ring
  · have h2 : ∀ j : Fin d, j < k → y j = 0 := fun j hj => hy j (hj.trans hkl)
    have h1 : (∀ j : Fin d, j < k → x j + y j = 0) ↔ (∀ j : Fin d, j < k → x j = 0) :=
      ⟨fun h j hj => by linarith [h j hj, h2 j hj], fun h j hj => by linarith [h j hj, h2 j hj]⟩
    rw [ite_eq_left h2, hy k hkl]
    by_cases h3 : ∀ j : Fin d, j < k → x j = 0
    · rw [ite_eq_left (h1.mpr h3), ite_eq_left h3]
      ring
    · rw [ite_eq_right (mt h1.mp h3), ite_eq_right h3]
      ring
  · by_cases hxy : ∀ j : Fin d, j < l → x j + y j = 0
    · have hk1 : ∀ j : Fin d, j < k → x j + y j = 0 := fun j hj => hxy j (hj.trans hkl)
      have hk2 : x k + y k = 0 := hxy k hkl
      have h1 : (∀ j : Fin d, j < k → x j = 0) ↔ (∀ j : Fin d, j < k → y j = 0) :=
        ⟨fun h j hj => by linarith [h j hj, hk1 j hj], fun h j hj => by linarith [h j hj, hk1 j hj]⟩
      rw [ite_eq_left hk1]
      by_cases h3 : ∀ j : Fin d, j < k → x j = 0
      · rw [ite_eq_left h3, ite_eq_left (h1.mp h3)]
        linarith
      · rw [ite_eq_right h3, ite_eq_right (mt h1.mpr h3)]
        linarith
    · rw [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy] at hl
      exact (hl (by ring)).elim

theorem rank_leadMap_defect (d : ℕ) (x y : Fin d → ℤ) :
    (leadMap d (x + y) - leadMap d x - leadMap d y).rank ≤ 1 := by
  have e : leadMap d (x + y) - leadMap d x - leadMap d y = Matrix.diagonal fun k =>
      ((leadEntry d (x + y) k - leadEntry d x k - leadEntry d y k : ℤ) : ℚ) := by
    ext a b
    simp only [leadMap, Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [e, Matrix.rank_diagonal, Fintype.card_le_one_iff]
  intro p q
  have hp := p.2
  have hq := q.2
  simp only [ne_eq, Int.cast_eq_zero] at hp hq
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hp (leadEntry_defect d x y _ _ h hq)
  · exact hq (leadEntry_defect d x y _ _ h hp)

theorem leadEntry_one (d : ℕ) (k : Fin d) :
    leadEntry d (fun _ => 1) k = if k.val = 0 then 1 else 0 := by
  unfold leadEntry
  split_ifs with hC hk hk
  · rfl
  · have h := hC ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩
      (Fin.lt_def.mpr (by show 0 < k.val; omega))
    simp at h
  · exact (hC fun j hj => absurd (Fin.lt_def.mp hj) (by omega)).elim
  · rfl

theorem leadEntry_single (d : ℕ) (i k : Fin d) :
    leadEntry d (Pi.single i 1) k = if k = i then 1 else 0 := by
  unfold leadEntry
  split_ifs with hC hki hki
  · subst hki
    simp
  · simp [hki]
  · subst hki
    exact (hC fun j hj => by simp [ne_of_lt hj]).elim
  · rfl

theorem leadMap_ones_sub (d : ℕ) :
    leadMap d (fun _ => 1) - ∑ i, leadMap d (Pi.single i 1) =
      Matrix.diagonal fun k : Fin d => if k.val = 0 then (0 : ℚ) else -1 := by
  ext a b
  rw [Matrix.sub_apply, Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    simp only [leadMap, Matrix.diagonal_apply_eq, leadEntry_one, leadEntry_single]
    push_cast
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a)]
    split_ifs <;> norm_num
  · simp only [leadMap, Matrix.diagonal_apply_ne _ hab, Finset.sum_const_zero, sub_zero]

theorem rank_leadMap_ones (d : ℕ) :
    (leadMap d (fun _ => 1) - ∑ i, leadMap d (Pi.single i 1)).rank = d - 1 := by
  rw [leadMap_ones_sub, Matrix.rank_diagonal]
  calc Fintype.card {k : Fin d // (if k.val = 0 then (0 : ℚ) else -1) ≠ 0} =
        Fintype.card {k : Fin d // ¬(k.val = 0)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun k => by split_ifs with h <;> simp [h])
    _ = Fintype.card (Fin d) - Fintype.card {k : Fin d // k.val = 0} :=
        Fintype.card_subtype_compl _
    _ = d - 1 := by
        rw [Fintype.card_fin]
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp
        · rw [Fintype.card_eq_one_iff.mpr
            ⟨⟨⟨0, hd⟩, rfl⟩, fun ⟨k, hk⟩ => Subtype.ext (Fin.ext hk)⟩]

theorem cor_lattice_prescribed (d : ℕ) : ∃ f : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℚ,
    f 0 = 0 ∧
      (∀ x : Fin d → ℤ, ∀ i : Fin d, x i ≠ 0 → (∀ j : Fin d, j < i → x j = 0) →
        f x = Matrix.single i i (x i : ℚ)) ∧
      (∀ x y, (f (x + y) - f x - f y).rank ≤ 1) ∧
        (f (fun _ => 1) - ∑ i, f (Pi.single i 1)).rank = d - 1 :=
  ⟨leadMap d, leadMap_zero d, leadMap_eq_single d, rank_leadMap_defect d, rank_leadMap_ones d⟩

end

end P0030
