module

public import P0031Rigidity.Theorems

public section

namespace P0031Rigidity

open Finset Matrix B0034.Statements B0092.Statements Filter

theorem latticePreimage_index_map_intCast {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ) :
    (latticePreimage (P.map ((↑) : ℤ → ℚ))).index = 1 := by
  rw [AddSubgroup.index_eq_one, eq_top_iff]
  intro x _
  rw [B0092.mem_latticePreimage]
  refine ⟨P *ᵥ x, fun i => ?_⟩
  simp [Matrix.mulVec, dotProduct]

theorem cor_index_eq_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℚ) :
    (latticePreimage A).index = 1 ↔
      ∃ P : Matrix (Fin n) (Fin n) ℤ, IsMonomial P ∧ (∀ i j, P i j = 0 ∨ P i j = 1 ∨ P i j = -1) ∧
        A = P.map ((↑) : ℤ → ℚ) := by
  constructor
  · intro h
    obtain ⟨P, hP, hs, hb⟩ := thm_orthogonal_near_signed_perm n A hn hA
    refine ⟨P, hP, hs, ?_⟩
    rw [h, Nat.cast_one, Real.log_one, zero_div, Real.zero_rpow (by norm_num), mul_zero,
      B0092.hsNorm_sq] at hb
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsum : ∑ i, ∑ j, (A.map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) i j ^ 2 ≤ 0 := by
      have := (div_le_iff₀ hn').mp hb
      rwa [zero_mul] at this
    ext i j
    have hle : (A.map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) i j ^ 2 ≤ 0 := by
      refine le_trans ?_ hsum
      calc (A.map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) i j ^ 2
          ≤ ∑ j', (A.map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) i j' ^ 2 :=
            Finset.single_le_sum (f := fun j' => (A.map ((↑) : ℚ → ℝ) -
              P.map ((↑) : ℤ → ℝ)) i j' ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
        _ ≤ ∑ i', ∑ j', (A.map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) i' j' ^ 2 :=
            Finset.single_le_sum (f := fun i' => ∑ j', (A.map ((↑) : ℚ → ℝ) -
              P.map ((↑) : ℤ → ℝ)) i' j' ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    have h0 : (A.map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) i j = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hle (sq_nonneg _))
    simp only [Matrix.sub_apply, Matrix.map_apply, sub_eq_zero] at h0
    simp only [Matrix.map_apply]
    refine (Rat.cast_injective : Function.Injective ((↑) : ℚ → ℝ)) ?_
    rw [h0, Rat.cast_intCast]
  · rintro ⟨P, -, -, rfl⟩
    exact latticePreimage_index_map_intCast P

theorem cor_index_sequence (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
    (A : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℚ)
    (hA : ∀ k, A k ∈ Matrix.orthogonalGroup (Fin (d k)) ℚ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      Real.log ((latticePreimage (A k)).index : ℝ) ≤ ε * d k) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ P : Matrix (Fin (d k)) (Fin (d k)) ℤ, IsMonomial P ∧
      (∀ i j, P i j = 0 ∨ P i j = 1 ∨ P i j = -1) ∧
      hsNorm ((A k).map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) ≤ ε := by
  intro ε hε
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = ε ^ 2 / (128 * Real.pi ^ 2) := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hc_def]
    exact div_pos (pow_pos hε 2) (by positivity)
  have hcε : 128 * Real.pi ^ 2 * c = ε ^ 2 := by
    rw [hc_def, mul_comm (128 * Real.pi ^ 2), div_mul_cancel₀ _ (by positivity)]
  filter_upwards [h (2 * c ^ 4) (mul_pos two_pos (pow_pos hc 4))] with k hk
  obtain ⟨P, hP, hs, hb⟩ := thm_orthogonal_near_signed_perm (d k) (A k) (hd k) (hA k)
  refine ⟨P, hP, hs, ?_⟩
  have hdk : (0 : ℝ) < d k := by exact_mod_cast hd k
  have h1 : Real.log ((latticePreimage (A k)).index : ℝ) / (2 * d k) ≤ c ^ 4 := by
    rw [div_le_iff₀ (mul_pos two_pos hdk)]
    linarith
  have h2 : (Real.log ((latticePreimage (A k)).index : ℝ) / (2 * d k)) ^ ((1 : ℝ) / 4) ≤ c := by
    calc _ ≤ (c ^ 4) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (div_nonneg (Real.log_natCast_nonneg _) (by positivity)) h1
            (by norm_num)
      _ = c := by
          rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast hc.le (by norm_num)]
  have h3 : hsNorm ((A k).map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) ^ 2 ≤ ε ^ 2 := by
    rw [← hcε]
    exact hb.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact le_of_pow_le_pow_left₀ two_ne_zero hε.le h3

end P0031Rigidity
