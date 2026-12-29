module

public import P0052.Theorems
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace P0052

open B0163.Statements Matrix

theorem rank_diagonal_eq_card {K : Type*} [Field K] [DecidableEq K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (w : ι → K) (s : Finset ι) (h : ∀ i, i ∈ s ↔ w i ≠ 0) :
    (diagonal w).rank = s.card := by
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

theorem rank_diagonal_two_le_one {K : Type*} [Field K] [DecidableEq K] (w : Fin 2 → K)
    (hw : w 0 = 0 ∨ w 1 = 0) : (diagonal w).rank ≤ 1 := by
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  rcases hw with hw | hw
  · calc _ ≤ ({1} : Finset (Fin 2)).card := Finset.card_le_card fun i hi => by
          have h := (Finset.mem_filter.1 hi).2
          fin_cases i
          · exact absurd hw h
          · simp
      _ = 1 := rfl
  · calc _ ≤ ({0} : Finset (Fin 2)).card := Finset.card_le_card fun i hi => by
          have h := (Finset.mem_filter.1 hi).2
          fin_cases i
          · simp
          · exact absurd hw h
      _ = 1 := rfl

theorem rank_two_sub_of_mul_self_eq_one (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A * A = 1) :
    (2 - A).rank = 2 := by
  have e1 : (2 - A) * (2 + A) = 4 - A * A := by
    noncomm_ring
    rw [add_comm]
    norm_num
  have e2 : (4 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = (3 : ℂ) • 1 := by
    rw [smul_one_eq_diagonal, diagonal_ofNat]
    norm_num
  have hM : (2 - A) * ((3 : ℂ)⁻¹ • (2 + A)) = 1 := by
    rw [Matrix.mul_smul, e1, hA, e2, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hdet := Matrix.isUnit_det_of_right_inverse hM
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 hdet), Fintype.card_fin]

noncomputable def twoGroupDiag (x : ZMod 2) : Fin 2 → ℂ := if x = 0 then ![4, 1] else ![2, 2]

noncomputable def twoGroupMap (x : ZMod 2) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal (twoGroupDiag x)) (by
    rw [det_diagonal, Fin.prod_univ_two]
    unfold twoGroupDiag
    split_ifs <;> norm_num)

theorem example_two_group :
    (∀ x y : ZMod 2, ((twoGroupMap (x + y) : Matrix (Fin 2) (Fin 2) ℂ) -
      twoGroupMap x * twoGroupMap y).rank ≤ 1) ∧
    (∀ ρ : Multiplicative (ZMod 2) →* GL (Fin 2) ℂ,
      ((twoGroupMap 1 : Matrix (Fin 2) (Fin 2) ℂ) - ρ (Multiplicative.ofAdd 1)).rank = 2) ∧
    ¬ AddLinearRankStable ℂ (ZMod 2) 1 := by
  have hv : ∀ x, (twoGroupMap x : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (twoGroupDiag x) :=
    fun x => rfl
  have h0 : twoGroupDiag 0 = ![4, 1] := ite_eq_left rfl
  have h1 : twoGroupDiag 1 = ![2, 2] := ite_eq_right (by decide)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hdef : ∀ x y : ZMod 2, ((twoGroupMap (x + y) : Matrix (Fin 2) (Fin 2) ℂ) -
      twoGroupMap x * twoGroupMap y).rank ≤ 1 := by
    intro x y
    rw [hv, hv, hv, diagonal_mul_diagonal, diagonal_sub]
    apply rank_diagonal_two_le_one
    rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
    · right
      norm_num [h0]
    · right
      norm_num [h0, h1]
    · right
      norm_num [h0, h1]
    · left
      rw [h11]
      norm_num [h0, h1]
  have hdist : ∀ ρ : Multiplicative (ZMod 2) →* GL (Fin 2) ℂ,
      ((twoGroupMap 1 : Matrix (Fin 2) (Fin 2) ℂ) - ρ (Multiplicative.ofAdd 1)).rank = 2 := by
    intro ρ
    have hAA : (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) *
        ρ (Multiplicative.ofAdd 1) = 1 := by
      rw [← Units.val_mul, ← map_mul, ← ofAdd_add, h11, ofAdd_zero, map_one, Units.val_one]
    have h2 : diagonal ![(2 : ℂ), 2] = 2 := by
      rw [← diagonal_ofNat]
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [hv, h1, h2]
    exact rank_two_sub_of_mul_self_eq_one _ hAA
  refine ⟨hdef, hdist, fun hst => ?_⟩
  obtain ⟨ρ, hρ⟩ := hst 2 1 twoGroupMap hdef
  have h := hρ 1
  rw [hdist ρ] at h
  norm_num at h

noncomputable def integerMap (j : ℤ) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal ![(2 : ℚ) ^ (1 - j), (2 : ℚ) ^ j]) (by
    rw [det_diagonal, Fin.prod_univ_two]
    exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) (zpow_ne_zero _ two_ne_zero))

theorem example_integer :
    (∀ a b : ℤ, ((integerMap (a + b) : Matrix (Fin 2) (Fin 2) ℚ) -
      integerMap a * integerMap b).rank ≤ 1) ∧
    ((integerMap 1 : Matrix (Fin 2) (Fin 2) ℚ) - 1).rank = 1 ∧
    ((integerMap 2 : Matrix (Fin 2) (Fin 2) ℚ) - 1).rank = 2 := by
  have hv : ∀ j, (integerMap j : Matrix (Fin 2) (Fin 2) ℚ) =
      diagonal ![(2 : ℚ) ^ (1 - j), (2 : ℚ) ^ j] := fun j => rfl
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · rw [hv, hv, hv, diagonal_mul_diagonal, diagonal_sub]
    apply rank_diagonal_two_le_one
    right
    simp [zpow_add₀ (two_ne_zero' ℚ)]
  · rw [hv, ← diagonal_one, diagonal_sub, rank_diagonal_eq_card _ {1}]
    · rfl
    · intro i
      fin_cases i <;> norm_num
  · rw [hv, ← diagonal_one, diagonal_sub, rank_diagonal_eq_card _ Finset.univ]
    · rfl
    · intro i
      fin_cases i <;> norm_num

def cycleFour : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]

theorem example_cycle_four :
    (cycleFour - cycleFour * diagonal ![(2 : ℚ), 2, 1, 1]).rank = 2 ∧
    (cycleFour * (cycleFour * diagonal ![(2 : ℚ), 2, 1, 1]) -
      cycleFour * diagonal ![(2 : ℚ), 2, 1, 1] * cycleFour).rank = 2 ∧
    (cycleFour ^ 2 - (cycleFour * diagonal ![(2 : ℚ), 2, 1, 1]) ^ 2).rank = 3 := by
  have hinv : cycleFour * cycleFourᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cycleFour, Matrix.mul_apply, Fin.sum_univ_four]
  have hU : IsUnit cycleFour.det := Matrix.isUnit_det_of_right_inverse hinv
  have hUU : IsUnit (cycleFour * cycleFour).det := by
    rw [det_mul]
    exact hU.mul hU
  have hDU : diagonal ![(2 : ℚ), 2, 1, 1] * cycleFour =
      cycleFour * diagonal ![(2 : ℚ), 1, 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleFour, Matrix.mul_apply, Matrix.diagonal_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [show cycleFour - cycleFour * diagonal ![(2 : ℚ), 2, 1, 1] =
        cycleFour * (1 - diagonal ![(2 : ℚ), 2, 1, 1]) by rw [Matrix.mul_sub, Matrix.mul_one],
      rank_mul_eq_right_of_isUnit_det _ _ hU, ← diagonal_one, diagonal_sub,
      rank_diagonal_eq_card _ {0, 1}]
    · rfl
    · intro i
      fin_cases i <;> norm_num
  · rw [show cycleFour * (cycleFour * diagonal ![(2 : ℚ), 2, 1, 1]) -
        cycleFour * diagonal ![(2 : ℚ), 2, 1, 1] * cycleFour =
        cycleFour * cycleFour * (diagonal ![(2 : ℚ), 2, 1, 1] - diagonal ![(2 : ℚ), 1, 1, 2]) by
        rw [Matrix.mul_assoc cycleFour (diagonal _) cycleFour, hDU, Matrix.mul_sub,
          Matrix.mul_assoc, Matrix.mul_assoc],
      rank_mul_eq_right_of_isUnit_det _ _ hUU, diagonal_sub, rank_diagonal_eq_card _ {1, 3}]
    · rfl
    · intro i
      fin_cases i <;> norm_num
  · rw [show cycleFour ^ 2 - (cycleFour * diagonal ![(2 : ℚ), 2, 1, 1]) ^ 2 =
        cycleFour * cycleFour *
          (1 - diagonal ![(2 : ℚ), 1, 1, 2] * diagonal ![(2 : ℚ), 2, 1, 1]) by
        rw [sq, sq, show cycleFour * diagonal ![(2 : ℚ), 2, 1, 1] *
            (cycleFour * diagonal ![(2 : ℚ), 2, 1, 1]) =
            cycleFour * (diagonal ![(2 : ℚ), 2, 1, 1] * cycleFour) *
              diagonal ![(2 : ℚ), 2, 1, 1] by simp only [Matrix.mul_assoc], hDU]
        simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc],
      rank_mul_eq_right_of_isUnit_det _ _ hUU, diagonal_mul_diagonal, ← diagonal_one,
      diagonal_sub, rank_diagonal_eq_card _ {0, 1, 3}]
    · rfl
    · intro i
      fin_cases i <;> norm_num

theorem val_finRotate_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  have hi := i.isLt
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem permMatrix_pow_eq {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
    (σ : Equiv.Perm n) (j : ℕ) : (σ ^ j).permMatrix R = σ.permMatrix R ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.permMatrix_one]
  | succ j ih => rw [pow_succ, Matrix.permMatrix_mul, ih, ← pow_succ']

theorem permMatrix_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
    (σ : Equiv.Perm n) : σ.permMatrix R * σ⁻¹.permMatrix R = 1 := by
  rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

theorem rank_one_sub_swap {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
    (a b : n) (hab : a ≠ b) : (1 - (Equiv.swap a b).permMatrix k).rank = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : n → k, u = Pi.single a 1 - Pi.single b 1 := ⟨_, rfl⟩
  have e : 1 - (Equiv.swap a b).permMatrix k = vecMulVec u u := by
    ext i j
    simp only [hu, Matrix.sub_apply, Matrix.one_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, Equiv.swap_apply_def]
    by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;>
      by_cases hjb : j = b <;> simp_all [eq_comm]
  rw [e]
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_
  have hsub : (vecMulVec u u).submatrix (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) = 1 := by
    ext i j
    rw [Subsingleton.elim i j]
    simp [hu, Matrix.vecMulVec_apply, hab]
  have h := Matrix.rank_submatrix_le (vecMulVec u u) (fun _ : Fin 1 => a) (fun _ : Fin 1 => a)
  rw [hsub, Matrix.rank_one, Fintype.card_fin] at h
  exact h

def shiftMatrix (k : Type*) [Field k] (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) k :=
  (finRotate (2 * m)).permMatrix k

def halfSwap (m : ℕ) (hm : 1 ≤ m) : Equiv.Perm (Fin (2 * m)) :=
  Equiv.swap ⟨0, by omega⟩ ⟨m, by omega⟩

theorem le_rank_of_shifted_identity {k : Type*} [Field k] (m : ℕ)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) k)
    (hB : ∀ i j : Fin m, B ⟨i, by have := i.isLt; omega⟩ ⟨j + m, by have := j.isLt; omega⟩ =
      if i = j then 1 else 0) : m ≤ B.rank := by
  have h := Matrix.rank_submatrix_le B
    (fun i : Fin m => (⟨i, by have := i.isLt; omega⟩ : Fin (2 * m)))
    (fun j : Fin m => (⟨j + m, by have := j.isLt; omega⟩ : Fin (2 * m)))
  have e : B.submatrix (fun i : Fin m => (⟨i, by have := i.isLt; omega⟩ : Fin (2 * m)))
      (fun j : Fin m => (⟨j + m, by have := j.isLt; omega⟩ : Fin (2 * m))) = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [hB, Matrix.one_apply]
  rw [e, Matrix.rank_one, Fintype.card_fin] at h
  exact h

theorem cor_single_commutator (k : Type*) [Field k] (m : ℕ) (hm : 1 ≤ m) :
    (shiftMatrix k m - shiftMatrix k m * (halfSwap m hm).permMatrix k).rank = 1 ∧
    (shiftMatrix k m * (shiftMatrix k m * (halfSwap m hm).permMatrix k) -
      shiftMatrix k m * (halfSwap m hm).permMatrix k * shiftMatrix k m).rank ≤ 2 ∧
    (shiftMatrix k m ^ m - (shiftMatrix k m * (halfSwap m hm).permMatrix k) ^ m).rank = m := by
  set σ := finRotate (2 * m)
  set τ := halfSwap m hm
  have hS : shiftMatrix k m = σ.permMatrix k := rfl
  rw [hS]
  have hSu : IsUnit (σ.permMatrix k).det :=
    Matrix.isUnit_det_of_right_inverse (permMatrix_mul_inv σ)
  have hτ1 : (1 - τ.permMatrix k).rank = 1 := by
    show (1 - (Equiv.swap (⟨0, by omega⟩ : Fin (2 * m)) ⟨m, by omega⟩).permMatrix k).rank = 1
    exact rank_one_sub_swap _ _ (by rw [Ne, Fin.mk.injEq]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [show σ.permMatrix k - σ.permMatrix k * τ.permMatrix k =
        σ.permMatrix k * (1 - τ.permMatrix k) by rw [Matrix.mul_sub, Matrix.mul_one],
      rank_mul_eq_right_of_isUnit_det _ _ hSu, hτ1]
  · have e : σ.permMatrix k * (σ.permMatrix k * τ.permMatrix k) -
        σ.permMatrix k * τ.permMatrix k * σ.permMatrix k =
        σ.permMatrix k * (σ.permMatrix k * (τ.permMatrix k - 1) +
          (1 - τ.permMatrix k) * σ.permMatrix k) := by noncomm_ring
    rw [e]
    refine (Matrix.rank_mul_le_right _ _).trans ((B0163.rank_add_le _ _).trans ?_)
    have h1 := Matrix.rank_mul_le_right (σ.permMatrix k) (τ.permMatrix k - 1)
    have h2 := Matrix.rank_mul_le_left (1 - τ.permMatrix k) (σ.permMatrix k)
    rw [B0163.rank_sub_comm] at h1
    omega
  · have hσv : ∀ x : Fin (2 * m), ((σ x : Fin (2 * m)) : ℕ) =
        if (x : ℕ) + 1 = 2 * m then 0 else (x : ℕ) + 1 := val_finRotate_eq (by omega)
    have hνv : ∀ x : Fin (2 * m), (((τ * σ) x : Fin (2 * m)) : ℕ) =
        if (x : ℕ) + 1 = 2 * m then m else if (x : ℕ) + 1 = m then 0 else (x : ℕ) + 1 := by
      intro x
      have hx := x.isLt
      have hs := hσv x
      show ((Equiv.swap (⟨0, by omega⟩ : Fin (2 * m)) ⟨m, by omega⟩ (σ x) : Fin (2 * m)) : ℕ) = _
      rw [Equiv.swap_apply_def]
      split_ifs at hs ⊢ <;> simp only [Fin.ext_iff] at * <;> omega
    have hνpow : ∀ j ≤ m, ∀ x : Fin (2 * m), ((((τ * σ) ^ j) x : Fin (2 * m)) : ℕ) =
        if (x : ℕ) < m then (if (x : ℕ) + j < m then (x : ℕ) + j else (x : ℕ) + j - m)
        else (if (x : ℕ) + j < 2 * m then (x : ℕ) + j else (x : ℕ) + j - m) := by
      intro j
      induction j with
      | zero =>
        intro _ x
        have := x.isLt
        rw [pow_zero, Equiv.Perm.one_apply]
        split_ifs <;> omega
      | succ j ih =>
        intro hj x
        have := x.isLt
        obtain ⟨v, hv⟩ : ∃ v, ((((τ * σ) ^ j) x : Fin (2 * m)) : ℕ) = v := ⟨_, rfl⟩
        have h1 := ih (by omega) x
        rw [hv] at h1
        rw [pow_succ', Equiv.Perm.mul_apply, hνv, hv]
        split_ifs at h1 ⊢ <;> omega
    have hνm : (τ * σ) ^ m = 1 := Equiv.ext fun x => Fin.ext (by
      have := x.isLt
      rw [hνpow m le_rfl x, Equiv.Perm.one_apply]
      split_ifs <;> omega)
    have hVm : (σ.permMatrix k * τ.permMatrix k) ^ m = 1 := by
      rw [← Matrix.permMatrix_mul, ← permMatrix_pow_eq, hνm, Matrix.permMatrix_one]
    have hσpow : ∀ j ≤ m, ∀ x : Fin (2 * m), (x : ℕ) < m → (((σ ^ j) x : Fin (2 * m)) : ℕ) =
        (x : ℕ) + j := by
      intro j
      induction j with
      | zero =>
        intro _ x _
        rw [pow_zero, Equiv.Perm.one_apply, add_zero]
      | succ j ih =>
        intro hj x hx
        rw [pow_succ', Equiv.Perm.mul_apply, hσv, ih (by omega) x hx, ite_eq_right (by omega)]
        omega
    have hσ2m : σ ^ (2 * m) = 1 := by
      have hc := isCycle_finRotate_of_le (show 2 ≤ 2 * m by omega)
      have ho : orderOf σ = 2 * m := by
        rw [hc.orderOf, support_finRotate_of_le (show 2 ≤ 2 * m by omega), Finset.card_univ,
          Fintype.card_fin]
      have h := pow_orderOf_eq_one σ
      rwa [ho] at h
    set A := σ.permMatrix k ^ m with hA
    have hAA : A * A = 1 := by
      rw [hA, ← pow_add, ← permMatrix_pow_eq, show m + m = 2 * m by ring, hσ2m,
        Matrix.permMatrix_one]
    have hprod : (A - 1) * (A + 1) = 0 := by
      rw [show (A - 1) * (A + 1) = A * A - 1 by noncomm_ring, hAA, sub_self]
    have hent : ∀ i j : Fin m, A ⟨i, by have := i.isLt; omega⟩ ⟨j + m, by have := j.isLt; omega⟩ =
        if i = j then 1 else 0 := by
      intro i j
      have hi := i.isLt
      rw [hA, ← permMatrix_pow_eq, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply]
      simp only [Option.mem_def, Option.some_inj, Fin.ext_iff,
        hσpow m le_rfl ⟨i, by omega⟩ hi]
      split_ifs <;> first | rfl | omega
    have hone : ∀ i j : Fin m, (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) k)
        ⟨i, by have := i.isLt; omega⟩ ⟨j + m, by have := j.isLt; omega⟩ = 0 := fun i j =>
      Matrix.one_apply_ne (by have := i.isLt; rw [Ne, Fin.mk.injEq]; omega)
    have hA1 : m ≤ (A - 1).rank := le_rank_of_shifted_identity m _ fun i j => by
      rw [Matrix.sub_apply, hent, hone, sub_zero]
    have hA2 : m ≤ (A + 1).rank := le_rank_of_shifted_identity m _ fun i j => by
      rw [Matrix.add_apply, hent, hone, add_zero]
    have hsyl := Matrix.rank_mul_ge (A - 1) (A + 1)
    rw [hprod, Matrix.rank_zero, Fintype.card_fin] at hsyl
    rw [hVm]
    omega

end P0052
