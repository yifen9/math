module

public import P0060.Theorems

public section

namespace P0060

open B0174.Statements

section Ranks

variable {F : Type*} [Field F]

theorem padDist_same {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    padDist A B = (A - B).rank := by
  rw [B0174.padDist_eq_of_le le_rfl, B0174.pad_self]

theorem padDist_self {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : padDist A A = 0 := by
  rw [padDist_same, sub_self, Matrix.rank_zero]

theorem rank_smul_le {n : ℕ} (c : F) (A : Matrix (Fin n) (Fin n) F) :
    (c • A).rank ≤ A.rank := by
  have h := Matrix.rank_mul_le_right (c • (1 : Matrix (Fin n) (Fin n) F)) A
  rwa [Matrix.smul_mul, Matrix.one_mul] at h

theorem rank_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) F) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Matrix.rank_zero, le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (B0174.rank_add_le_add _ _).trans (Nat.add_le_add_left ih _)

theorem rank_conj_le {n : ℕ} (P M Q : Matrix (Fin n) (Fin n) F) :
    (P * M * Q).rank ≤ M.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem eq_zero_of_rank_lt {n L : ℕ} (hnL : n ≤ L) (M : Matrix (Fin n) (Fin n) F) (δ : ℝ)
    (h : (M.rank : ℝ) < min δ (1 / ((L : ℝ) + 1)) * n) : M = 0 := by
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have h1 : min δ (1 / ((L : ℝ) + 1)) * n ≤ 1 / ((L : ℝ) + 1) * n :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
  have h2 : 1 / ((L : ℝ) + 1) * n ≤ 1 / ((L : ℝ) + 1) * L :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hnL) (by positivity)
  have h3 : 1 / ((L : ℝ) + 1) * L < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hL]
    linarith
  have h4 : M.rank < 1 := by
    have h5 : (M.rank : ℝ) < 1 := by linarith
    exact_mod_cast h5
  exact B0174.eq_zero_of_rank_eq_zero M (by omega)

end Ranks

theorem isMonomial_one {F : Type*} [Field F] (n : ℕ) :
    B0034.Statements.IsMonomial (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i => ⟨i, by simp, fun j hj => ?_⟩, fun j => ⟨j, by simp, fun i hi => ?_⟩⟩
  · by_contra h
    exact hj (Matrix.one_apply_ne fun e => h e.symm)
  · by_contra h
    exact hi (Matrix.one_apply_ne h)

end P0060
