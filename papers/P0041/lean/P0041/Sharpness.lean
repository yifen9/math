module

public import B0120

public section

namespace P0041

open Module Matrix B0120

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]

theorem characterSum_neg_single_field (ψ : AddChar F K) (ρ : F) :
    characterSum ψ (fun x => if x = 0 then -1 else (0 : Matrix (Fin 1) (Fin 1) K)) ρ = -1 := by
  simp [characterSum, smul_ite]

omit [DecidableEq F] in
theorem characterSum_zero_fun_field (ψ : AddChar F K) (σ : F) :
    characterSum ψ (0 : F → Matrix (Fin 1) (Fin 1) K) σ = 0 := by
  simp [characterSum]

theorem fiberOperator_neg_single_field (ψ : AddChar F K) (c l : F) :
    fiberOperator ψ (fun _ : Fin 1 => c) (fun x => if x = 0 then -1 else 0) 0 l =
      (ψ (l * c) - 1) • LinearMap.id := by
  have hm : centralCharacter ψ (fun _ : Fin 1 => c) l + -1 =
      (ψ (l * c) - 1) • (1 : Matrix (Fin 1) (Fin 1) K) := by
    ext i j
    simp [centralCharacter, Subsingleton.elim i j, sub_eq_add_neg]
  refine LinearMap.ext fun η => funext fun u => ?_
  rw [fiberOperator_apply, characterSum_neg_single_field, hm, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  simp

theorem finrank_range_fiberOperator_of_eq_field (ψ : AddChar F K) (c l : F)
    (h : ψ (l * c) = 1) :
    finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ : Fin 1 => c)
      (fun x => if x = 0 then -1 else 0) 0 l)) = 0 := by
  rw [fiberOperator_neg_single_field, h, sub_self, zero_smul, LinearMap.range_zero, finrank_bot]

theorem finrank_range_fiberOperator_of_ne_field (ψ : AddChar F K) (c l : F)
    (h : ψ (l * c) ≠ 1) :
    finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ : Fin 1 => c)
      (fun x => if x = 0 then -1 else 0) 0 l)) = Fintype.card F := by
  rw [fiberOperator_neg_single_field, LinearMap.range_smul _ _ (sub_ne_zero.2 h),
    LinearMap.range_id, finrank_top, Module.finrank_pi_fintype]
  simp

theorem cor_half_sharp (hF : ringChar F = 2) (hK : ringChar K ≠ 2) (c : F) (hc : c ≠ 0) :
    2 * (convolutionMatrix (heisenbergSum (fun _ : Fin 1 => c)
      (fun x => if x = 0 then -1 else (0 : Matrix (Fin 1) (Fin 1) K)) 0)).rank =
      Fintype.card F ^ 3 := by
  classical
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  obtain ⟨ψ, hψ1, hψpm⟩ := exists_sign_character (K := K) hF
  have hneg : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hψ : ψ ≠ 1 := fun h => hneg (by rw [← hψ1, h, _root_.one_apply])
  have : CharP F 2 := ringChar.of_eq hF
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  have hq : (Fintype.card F : K) ≠ 0 := by
    rw [hcard]; push_cast; exact pow_ne_zero _ h2
  have hrank := rank_convolutionMatrix_eq ψ hψ hq (fun _ : Fin 1 => c)
    (fun x => if x = 0 then -1 else 0) 0
  have h0 : ∀ ρ σ, (1 + characterSum ψ (fun x => if x = 0 then -1 else
      (0 : Matrix (Fin 1) (Fin 1) K)) ρ +
        characterSum ψ (0 : F → Matrix (Fin 1) (Fin 1) K) σ).rank = 0 := fun ρ σ => by
    rw [characterSum_neg_single_field, characterSum_zero_fun_field, add_zero, add_neg_cancel,
      Matrix.rank_zero]
  simp only [h0, Finset.sum_const_zero, zero_add] at hrank
  have hfib : ∀ l, finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ : Fin 1 => c)
      (fun x => if x = 0 then -1 else 0) 0 l)) =
      Fintype.card F * (if ψ (l * c) = 1 then 0 else 1) := fun l => by
    by_cases h : ψ (l * c) = 1
    · rw [finrank_range_fiberOperator_of_eq_field ψ c l h, ite_eq_left h, mul_zero]
    · rw [finrank_range_fiberOperator_of_ne_field ψ c l h, ite_eq_right h, mul_one]
  have hsum : ∑ l ∈ Finset.univ.erase 0, finrank K ↥(LinearMap.range (fiberOperator ψ
      (fun _ : Fin 1 => c) (fun x => if x = 0 then -1 else 0) 0 l)) =
      Fintype.card F * ∑ l, (if ψ (l * c) = 1 then 0 else 1) := by
    rw [Finset.sum_erase _ (by rw [hfib, zero_mul, AddChar.map_zero_eq_one, ite_eq_left rfl,
      mul_zero]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => hfib l
  have hshift : ∀ l, ψ ((l + c⁻¹) * c) = -ψ (l * c) := fun l => by
    rw [add_mul, AddChar.map_add_eq_mul, inv_mul_cancel₀ hc, hψ1, mul_neg_one]
  have hgf : ∑ l, (if ψ (l * c) = 1 then 1 else 0) = ∑ l, (if ψ (l * c) = 1 then 0 else 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight c⁻¹) (fun l => if ψ (l * c) = 1 then 1 else 0)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hψpm (l * c) with h | h
    · have e : ψ ((l + c⁻¹) * c) = -1 := by rw [hshift, h]
      simp [Equiv.coe_addRight, e, h, hneg]
    · have e : ψ ((l + c⁻¹) * c) = 1 := by rw [hshift, h, neg_neg]
      simp [Equiv.coe_addRight, e, h, hneg]
  have hfg : ∑ l, (if ψ (l * c) = 1 then 0 else 1) + ∑ l, (if ψ (l * c) = 1 then 1 else 0) =
      Fintype.card F := by
    rw [← Finset.sum_add_distrib]
    have e : ∀ l : F, ((if ψ (l * c) = 1 then 0 else 1) + if ψ (l * c) = 1 then 1 else 0) = 1 :=
      fun l => by split_ifs <;> rfl
    simp only [e, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [hrank, hsum]
  have h2' : 2 * ∑ l, (if ψ (l * c) = 1 then 0 else 1) = Fintype.card F := by omega
  calc 2 * (Fintype.card F * (Fintype.card F * ∑ l, (if ψ (l * c) = 1 then 0 else 1))) =
        Fintype.card F * Fintype.card F * (2 * ∑ l, (if ψ (l * c) = 1 then 0 else 1)) := by ring
    _ = Fintype.card F ^ 3 := by rw [h2']; ring

theorem cor_half_sharp_const (hF : ringChar F = 2) (hK : ringChar K ≠ 2) (C : ℝ) (hC : C < 2) :
    ∃ (c : Fin 1 → F) (A B : F → Matrix (Fin 1) (Fin 1) K), c 0 ≠ 0 ∧
      C * ((convolutionMatrix (heisenbergSum c A B)).rank : ℝ) < (Fintype.card F : ℝ) ^ 3 * 1 := by
  refine ⟨fun _ => 1, fun x => if x = 0 then -1 else 0, 0, one_ne_zero, ?_⟩
  have h := cor_half_sharp hF hK 1 one_ne_zero
  have hq : 0 < Fintype.card F ^ 3 := pow_pos Fintype.card_pos 3
  have hr : 0 < (convolutionMatrix (heisenbergSum (fun _ : Fin 1 => (1 : F))
      (fun x => if x = 0 then -1 else (0 : Matrix (Fin 1) (Fin 1) K)) 0)).rank := by
    omega
  have hR : (2 : ℝ) * ((convolutionMatrix (heisenbergSum (fun _ : Fin 1 => (1 : F))
      (fun x => if x = 0 then -1 else (0 : Matrix (Fin 1) (Fin 1) K)) 0)).rank : ℝ) =
      (Fintype.card F : ℝ) ^ 3 := by exact_mod_cast h
  rw [mul_one, ← hR]
  exact mul_lt_mul_of_pos_right hC (by exact_mod_cast hr)

end P0041
