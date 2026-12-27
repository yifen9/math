module

public import P0035.Theorems
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace P0035

open Finset Matrix B0088

def blockSplit (m : ℕ) : Fin (4 * (m + 1)) ≃ Fin 4 × Fin (m + 1) where
  toFun x := (⟨x.val % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨x.val / 4, by have := x.isLt; omega⟩)
  invFun p := ⟨p.1.val + 4 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv x := Fin.ext (by show x.val % 4 + 4 * (x.val / 4) = x.val; omega)
  right_inv p := Prod.ext
    (Fin.ext (by show (p.1.val + 4 * p.2.val) % 4 = p.1.val; have := p.1.isLt; omega))
    (Fin.ext (by show (p.1.val + 4 * p.2.val) / 4 = p.2.val; have := p.1.isLt; omega))

noncomputable def walsh (r c : ℕ) : ℝ := (-1) ^ (r % 2 * (c % 2) + r / 2 * (c / 2)) / 2

noncomputable def walshBlock : Matrix (Fin 4) (Fin 4) ℝ := of fun r c => walsh r.val c.val

noncomputable def walshMatrix (m : ℕ) : Matrix (Fin (4 * (m + 1))) (Fin (4 * (m + 1))) ℝ :=
  (blockDiagonal fun _ : Fin (m + 1) => walshBlock).submatrix (blockSplit m) (blockSplit m)

noncomputable def walshEigenvalue (I y : ℕ) : ℝ :=
  if y / 4 < I then 1 - (-1) ^ (y % 4 % 2) else 1 - (-1) ^ (y % 4 / 2)

theorem walsh_orthogonal (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    walsh 0 i * walsh 0 j + walsh 1 i * walsh 1 j + walsh 2 i * walsh 2 j +
      walsh 3 i * walsh 3 j = if i = j then 1 else 0 := by
  interval_cases i <;> interval_cases j <;> norm_num [walsh]

theorem walsh_orthogonal' (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    walsh i 0 * walsh j 0 + walsh i 1 * walsh j 1 + walsh i 2 * walsh j 2 +
      walsh i 3 * walsh j 3 = if i = j then 1 else 0 := by
  interval_cases i <;> interval_cases j <;> norm_num [walsh]

theorem walsh_flip_low (r c : ℕ) (hr : r < 4) (hc : c < 4) :
    walsh (if r % 2 = 0 then r + 1 else r - 1) c = (-1) ^ (c % 2) * walsh r c := by
  interval_cases r <;> interval_cases c <;> norm_num [walsh]

theorem walsh_flip_high (r c : ℕ) (hr : r < 4) (hc : c < 4) :
    walsh (if r < 2 then r + 2 else r - 2) c = (-1) ^ (c / 2) * walsh r c := by
  interval_cases r <;> interval_cases c <;> norm_num [walsh]

theorem walshBlock_transpose_mul : walshBlockᵀ * walshBlock = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  have h := walsh_orthogonal i.val j.val i.isLt j.isLt
  by_cases hij : i = j
  · rw [ite_eq_left (congrArg Fin.val hij)] at h
    rw [ite_eq_left hij]
    exact h
  · rw [ite_eq_right fun e => hij (Fin.ext e)] at h
    rw [ite_eq_right hij]
    exact h

theorem walshBlock_mul_transpose : walshBlock * walshBlockᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  have h := walsh_orthogonal' i.val j.val i.isLt j.isLt
  by_cases hij : i = j
  · rw [ite_eq_left (congrArg Fin.val hij)] at h
    rw [ite_eq_left hij]
    exact h
  · rw [ite_eq_right fun e => hij (Fin.ext e)] at h
    rw [ite_eq_right hij]
    exact h

theorem walshMatrix_apply (m : ℕ) (x y : Fin (4 * (m + 1))) :
    walshMatrix m x y = if x.val / 4 = y.val / 4 then walsh (x.val % 4) (y.val % 4) else 0 := by
  by_cases h : x.val / 4 = y.val / 4
  · have h' : (blockSplit m x).2 = (blockSplit m y).2 := Fin.ext h
    rw [ite_eq_left h, walshMatrix, submatrix_apply, blockDiagonal_apply, ite_eq_left h']
    rfl
  · have h' : (blockSplit m x).2 ≠ (blockSplit m y).2 := fun e => h (congrArg Fin.val e)
    rw [ite_eq_right h, walshMatrix, submatrix_apply, blockDiagonal_apply, ite_eq_right h']

theorem walshMatrix_transpose_mul (m : ℕ) : (walshMatrix m)ᵀ * walshMatrix m = 1 := by
  have hB : (blockDiagonal fun _ : Fin (m + 1) => walshBlock)ᵀ *
      blockDiagonal (fun _ : Fin (m + 1) => walshBlock) = 1 := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, walshBlock_transpose_mul]
    exact blockDiagonal_one
  rw [walshMatrix, transpose_submatrix, submatrix_mul_equiv, hB, submatrix_one_equiv]

theorem walshMatrix_mul_transpose (m : ℕ) : walshMatrix m * (walshMatrix m)ᵀ = 1 := by
  have hB : blockDiagonal (fun _ : Fin (m + 1) => walshBlock) *
      (blockDiagonal fun _ : Fin (m + 1) => walshBlock)ᵀ = 1 := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, walshBlock_mul_transpose]
    exact blockDiagonal_one
  rw [walshMatrix, transpose_submatrix, submatrix_mul_equiv, hB, submatrix_one_equiv]

theorem blockPairing_mod (I x : ℕ) : blockPairing I x / 4 = x / 4 ∧
    (x / 4 < I → blockPairing I x % 4 = if x % 4 % 2 = 0 then x % 4 + 1 else x % 4 - 1) ∧
    (I ≤ x / 4 → blockPairing I x % 4 = if x % 4 < 2 then x % 4 + 2 else x % 4 - 2) := by
  have h := blockPairing_spec I x
  refine ⟨by omega, fun hx => ?_, fun hx => ?_⟩ <;> split_ifs <;> omega

theorem walshMatrix_sub (m I : ℕ) (x y z : Fin (4 * (m + 1))) (hz : z.val = blockPairing I x.val) :
    walshMatrix m x y - walshMatrix m z y = walshMatrix m x y * walshEigenvalue I y.val := by
  obtain ⟨h1, h2, h3⟩ := blockPairing_mod I x.val
  have hr : x.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hc : y.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [walshMatrix_apply, walshMatrix_apply, hz, h1]
  by_cases hxy : x.val / 4 = y.val / 4
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    by_cases hI : x.val / 4 < I
    · rw [h2 hI, walsh_flip_low _ _ hr hc, walshEigenvalue,
        ite_eq_left (show y.val / 4 < I by omega)]
      ring
    · rw [h3 (by omega), walsh_flip_high _ _ hr hc, walshEigenvalue,
        ite_eq_right (show ¬y.val / 4 < I by omega)]
      ring
  · rw [ite_eq_right hxy, ite_eq_right hxy]
    ring

theorem walshEigenvalue_cases (I y : ℕ) : walshEigenvalue I y = 0 ∨ walshEigenvalue I y = 2 := by
  have h : ∀ k : ℕ, k < 2 → (1 - (-1 : ℝ) ^ k = 0 ∨ 1 - (-1 : ℝ) ^ k = 2) := by
    intro k hk
    interval_cases k <;> norm_num
  rw [walshEigenvalue]
  split_ifs
  · exact h _ (by omega)
  · exact h _ (by omega)

theorem matchingFamily_mul_walshMatrix {m : ℕ} (i : Fin m) :
    matchingFamily m i * walshMatrix m =
      walshMatrix m * diagonal fun y => walshEigenvalue (i.val + 1) y.val := by
  ext x y
  rw [mul_diagonal]
  have e : (matchingFamily m i * walshMatrix m) x y =
      (matchingFamily m i *ᵥ fun z => walshMatrix m z y) x := rfl
  rw [e, matchingFamily, matchingLaplacian_mulVec]
  exact walshMatrix_sub m (i.val + 1) x y _ rfl

theorem matchingFamily_orthogonal_diagonal (m : ℕ) :
    ∃ U : Matrix (Fin (4 * (m + 1))) (Fin (4 * (m + 1))) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ∀ i : Fin m, ∃ d : Fin (4 * (m + 1)) → ℝ, (∀ x, d x = 0 ∨ d x = 2) ∧
        Uᵀ * matchingFamily m i * U = diagonal d := by
  refine ⟨walshMatrix m, walshMatrix_transpose_mul m, walshMatrix_mul_transpose m, fun i =>
    ⟨fun y => walshEigenvalue (i.val + 1) y.val, fun y => walshEigenvalue_cases _ _, ?_⟩⟩
  rw [Matrix.mul_assoc, matchingFamily_mul_walshMatrix, ← Matrix.mul_assoc,
    walshMatrix_transpose_mul, Matrix.one_mul]

end P0035
