module

public import P0031.Bounds

@[expose] public section

namespace P0031

open Finset Matrix B0034 B0034.Statements

def ternaryB : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, -1]

def ternaryA : Matrix (Fin (2 + 2)) (Fin (2 + 2)) (ZMod 3) :=
  !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem det_ternaryB : ternaryB.det = 1 := by
  rw [Matrix.det_fin_two]
  decide +kernel

theorem ternaryB_ne_zero : ∀ a b : Fin 2, ternaryB a b ≠ 0 := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem minor_ternaryB_ne_zero_iff (I J : Finset (Fin 2)) :
    minor ternaryB I J ≠ 0 ↔ I.card = J.card := by
  constructor
  · intro h
    by_contra hc
    exact h (minor_eq_zero_of_card_ne _ fun h' => hc h'.symm)
  · intro hc
    have hle : I.card ≤ 2 := card_finset_fin_le I
    rcases (show I.card = 0 ∨ I.card = 1 ∨ I.card = 2 by omega) with h0 | h1 | h2
    · rw [card_eq_zero.mp h0, card_eq_zero.mp (show J.card = 0 by omega), minor_empty]
      exact one_ne_zero
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
      obtain ⟨b, rfl⟩ := card_eq_one.mp (show J.card = 1 by omega)
      rw [minor_eq_det _ (card_singleton a) (card_singleton b), Matrix.det_unique]
      simpa using ternaryB_ne_zero a b
    · have hI : I = univ := eq_univ_of_card I (by rw [h2, Fintype.card_fin])
      have hJ : J = univ := eq_univ_of_card J (by rw [← hc, h2, Fintype.card_fin])
      subst hI hJ
      rw [minor_ne_zero_iff]
      refine ⟨rfl, ?_⟩
      have h : (ternaryB.submatrix (Subtype.val : ↥(univ : Finset (Fin 2)) → Fin 2)
          (Subtype.val : ↥(univ : Finset (Fin 2)) → Fin 2)).rank = ternaryB.rank :=
        Matrix.rank_submatrix ternaryB
          (Equiv.subtypeUnivEquiv (fun x : Fin 2 => mem_univ x))
          (Equiv.subtypeUnivEquiv (fun x : Fin 2 => mem_univ x))
      have hdet : ternaryB.det ≠ 0 := by
        rw [det_ternaryB]
        exact one_ne_zero
      rw [h, Matrix.rank_of_det_ne_zero hdet, card_univ]

theorem minorCount_ternaryB : minorCount ternaryB = 6 := by
  rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_congr (q := fun p : Finset (Fin 2) × Finset (Fin 2) => p.1.card = p.2.card)
      (fun p _ => minor_ternaryB_ne_zero_iff p.1 p.2)]
  decide +kernel

theorem isUnit_ternaryB_sub {P : Matrix (Fin 2) (Fin 2) (ZMod 3)} (hP : IsMonomial P) :
    IsUnit (ternaryB - P) := by
  obtain ⟨σ, w, hw, hPw⟩ := exists_perm_of_isMonomial hP
  have key : ∀ (s0 s1 : Fin 2) (w0 w1 : ZMod 3), s0 ≠ s1 → w0 ≠ 0 → w1 ≠ 0 →
      (ternaryB 0 0 - if 0 = s0 then w0 else 0) * (ternaryB 1 1 - if 1 = s1 then w1 else 0) -
        (ternaryB 0 1 - if 1 = s0 then w0 else 0) *
          (ternaryB 1 0 - if 0 = s1 then w1 else 0) ≠ 0 := by
    decide +kernel
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, hPw, hPw, hPw, hPw]
  exact key (σ 0) (σ 1) (w 0) (w 1) (σ.injective.ne (by decide)) (hw 0) (hw 1)

theorem ternaryA_submatrix :
    ternaryA.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks ternaryB 0 0 (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> decide

theorem isUnit_ternaryA : IsUnit ternaryA := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← Matrix.det_submatrix_equiv_self finSumFinEquiv ternaryA, ternaryA_submatrix,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, det_ternaryB]
  exact one_ne_zero

theorem minorCount_ternaryA : minorCount ternaryA = 24 := by
  have h1 := minorCount_of_submatrix_eq ternaryB (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ternaryA
    ternaryA_submatrix
  have h2 := (cor_monomial_iff (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (by rw [Matrix.rank_one, Fintype.card_fin])).2 (isMonomial_one (ZMod 3) 2)
  calc minorCount ternaryA = 6 * 2 ^ 2 := by rw [h1, minorCount_ternaryB, h2]
    _ = 24 := by norm_num

theorem le_rank_ternaryA_sub {P : Matrix (Fin (2 + 2)) (Fin (2 + 2)) (ZMod 3)}
    (hP : IsMonomial P) : 2 ≤ (ternaryA - P).rank := by
  obtain ⟨σ, w, hw, hPw⟩ := exists_perm_of_isMonomial hP
  have key : ∀ (s0 s1 : Fin (2 + 2)) (w0 w1 : ZMod 3), s0 ≠ s1 → w0 ≠ 0 → w1 ≠ 0 →
      ∃ j1 j2 : Fin (2 + 2),
        (ternaryA 0 j1 - if j1 = s0 then w0 else 0) *
            (ternaryA 1 j2 - if j2 = s1 then w1 else 0) -
          (ternaryA 0 j2 - if j2 = s0 then w0 else 0) *
            (ternaryA 1 j1 - if j1 = s1 then w1 else 0) ≠ 0 := by
    decide +kernel
  obtain ⟨j1, j2, hj⟩ := key (σ 0) (σ 1) (w 0) (w 1) (σ.injective.ne (by decide)) (hw 0) (hw 1)
  have e : ∀ a b, (ternaryA - P) a b = ternaryA a b - if b = σ a then w a else 0 :=
    fun a b => by rw [Matrix.sub_apply, hPw]
  have hdet : ((ternaryA - P).submatrix ![0, 1] ![j1, j2]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, e]
    exact hj
  have h1 := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at h1
  have h2 := Matrix.rank_submatrix_le (ternaryA - P) ![0, 1] ![j1, j2]
  omega

theorem rank_ternaryA_sub_one : (ternaryA - 1).rank = 2 := by
  refine le_antisymm ?_ (le_rank_ternaryA_sub (isMonomial_one (ZMod 3) (2 + 2)))
  have hz : ∀ i ∉ ({0, 1} : Finset (Fin (2 + 2))), ∀ j, (ternaryA - 1) i j = 0 := by
    intro i hi j
    fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hi | decide
  exact (rank_le_of_zero_rows _ _ hz).trans (by decide)

theorem cor_ternary :
    minorCount ternaryB = 6 ∧
      (∀ P : Matrix (Fin 2) (Fin 2) (ZMod 3), IsMonomial P → IsUnit (ternaryB - P)) ∧
      ternaryA.submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks ternaryB 0 0 (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
      IsUnit ternaryA ∧ minorCount ternaryA = 24 ∧
      (∀ P : Matrix (Fin (2 + 2)) (Fin (2 + 2)) (ZMod 3), IsMonomial P →
        2 ≤ (ternaryA - P).rank) ∧
      (ternaryA - 1).rank = 2 :=
  ⟨minorCount_ternaryB, fun _ hP => isUnit_ternaryB_sub hP, ternaryA_submatrix,
    isUnit_ternaryA, minorCount_ternaryA, fun _ hP => le_rank_ternaryA_sub hP,
    rank_ternaryA_sub_one⟩

theorem ternary_constant_le (C : ℝ)
    (hC : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 3)), IsUnit A →
      ∃ P : Matrix (Fin n) (Fin n) (ZMod 3), IsMonomial P ∧
        ((A - P).rank : ℝ) ≤ C * (Real.logb 2 (minorCount A) - n)) :
    2 / Real.logb 2 (3 / 2) ≤ C := by
  obtain ⟨P, hP, hr⟩ := hC (2 + 2) ternaryA isUnit_ternaryA
  have h2 : (2 : ℝ) ≤ (ternaryA - P).rank := by exact_mod_cast le_rank_ternaryA_sub hP
  have hm : (minorCount ternaryA : ℝ) = 3 / 2 * (2 : ℝ) ^ (2 + 2 : ℕ) := by
    rw [minorCount_ternaryA]
    norm_num
  have hL : Real.logb 2 (minorCount ternaryA : ℝ) =
      Real.logb 2 (3 / 2) + ((2 + 2 : ℕ) : ℝ) := by
    rw [hm, Real.logb_mul (by norm_num) (by positivity), logb_two_pow]
  rw [hL, add_sub_cancel_right] at hr
  have hpos : 0 < Real.logb 2 (3 / 2) := Real.logb_pos one_lt_two (by norm_num)
  rw [div_le_iff₀ hpos]
  linarith

end P0031
