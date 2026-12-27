module

public import B0120

public section

namespace P0041

open Module Matrix B0120

theorem rank_map_ringHom {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
    (φ : K →+* L) (M : Matrix n n K) : (M.map φ).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form M
  obtain ⟨w, hw⟩ : ∃ w : n → K, (fromBlocks 1 0 0 0 :
      Matrix (Fin M.rank ⊕ Fin (Fintype.card n - M.rank))
        (Fin M.rank ⊕ Fin (Fintype.card n - M.rank)) K).submatrix e e = diagonal w :=
    ⟨_, by rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv]⟩
  have hVd := (isUnit_iff_isUnit_det V).1 hV
  have hUd := (isUnit_iff_isUnit_det U).1 hU
  have hVd' : IsUnit (V.map φ).det := by
    have := hVd.map φ
    rwa [RingHom.map_det, RingHom.mapMatrix_apply] at this
  have hUd' : IsUnit (U.map φ).det := by
    have := hUd.map φ
    rwa [RingHom.map_det, RingHom.mapMatrix_apply] at this
  have hK : (V * M * U).rank = M.rank := by
    rw [rank_mul_eq_left_of_isUnit_det U _ hUd, rank_mul_eq_right_of_isUnit_det V M hVd]
  have hL : ((V * M * U).map φ).rank = (M.map φ).rank := by
    rw [Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ hUd',
      rank_mul_eq_right_of_isUnit_det _ _ hVd']
  have hd : ((diagonal w).map φ).rank = (diagonal w).rank := by
    rw [diagonal_map (map_zero φ), rank_diagonal, rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => map_ne_zero φ)
  rw [← hL, h, hw, hd, ← hw, ← h, hK]

theorem heisenbergSum_map {F K L : Type*} [Field F] [DecidableEq F] [Field K] [Field L]
    (φ : K →+* L) {b : ℕ} (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K) (g : F × F × F) :
    (heisenbergSum c A B g).map φ =
      heisenbergSum c (fun x => (A x).map φ) (fun y => (B y).map φ) g := by
  ext i j
  simp only [heisenbergSum, Matrix.map_apply, Matrix.add_apply]
  split_ifs <;> simp [Matrix.diagonal_apply, apply_ite φ]

theorem convolutionMatrix_heisenbergSum_map {F K L : Type*} [Field F] [DecidableEq F] [Field K]
    [Field L] (φ : K →+* L) {b : ℕ} (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K) :
    (convolutionMatrix (heisenbergSum c A B)).map φ =
      convolutionMatrix (heisenbergSum c (fun x => (A x).map φ) (fun y => (B y).map φ)) := by
  ext p p'
  rw [Matrix.map_apply]
  change φ (heisenbergSum c A B _ p.2 p'.2) = heisenbergSum c _ _ _ p.2 p'.2
  rw [← heisenbergSum_map φ c A B, Matrix.map_apply]

theorem cor_half_char {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}
    (hFK : ringChar K ≠ ringChar F) (c : Fin b → F) (hc : ∀ i, c i ≠ 0)
    (A B : F → Matrix (Fin b) (Fin b) K) :
    Fintype.card F ^ 3 * b ≤ 2 * (convolutionMatrix (heisenbergSum c A B)).rank := by
  set χ := AddChar.FiniteField.primitiveChar F K hFK
  have hψ : χ.char ≠ 1 := by
    intro h
    have h1 := χ.prim (one_ne_zero : (1 : F) ≠ 0)
    rw [AddChar.mulShift_one, h] at h1
    exact h1 rfl
  have hp : ¬ringChar K ∣ ringChar F := by
    have hpp : (ringChar F).Prime := CharP.char_is_prime F _
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hr | hr
    · exact mt (Nat.Prime.dvd_iff_eq hpp (Nat.Prime.ne_one hr)).mp hFK.symm
    · rw [hr]
      exact fun hf => Nat.Prime.ne_zero hpp (zero_dvd_iff.mp hf)
  have hpK : (ringChar F : K) ≠ 0 := fun h => hp ((ringChar.spec K _).1 h)
  obtain ⟨n, -, hcard⟩ := FiniteField.card F (ringChar F)
  have hqK : (Fintype.card F : K) ≠ 0 := by
    rw [hcard]; push_cast; exact pow_ne_zero _ hpK
  have hqL : (Fintype.card F : CyclotomicField χ.n K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (CyclotomicField χ.n K))]
    exact (map_ne_zero _).2 hqK
  have hmain := diagonalShift_rank χ.char hψ hqL c hc (fun x => (A x).map (algebraMap K _))
    (fun y => (B y).map (algebraMap K _))
  rwa [← convolutionMatrix_heisenbergSum_map, rank_map_ringHom] at hmain

end P0041
