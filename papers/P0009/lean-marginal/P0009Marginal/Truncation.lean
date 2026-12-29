module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_normalised_truncation_eq [Nonempty ι] (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1)
    (μ : κ → ℝ) (hμ : ∀ k, 0 ≤ μ k) (hμ1 : ∑ k, μ k = 1) {c η : ℝ} (hc : 0 ≤ c)
    (hηdef : ∑ k, (if c < μ k then μ k else 0) = η) (hη : η < 1) :
    ∃ Γ : Matrix ι ι ℂ, Γ.PosSemidef ∧ Γ.trace = 1 ∧ lamMax Γ ≤ c / (1 - η) ∧
      purifiedDistance (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) Γ = Real.sqrt η ∧
      traceDistance (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) Γ = η := by
  have hs : 0 < 1 - η := by linarith
  have hη0 : 0 ≤ η := by
    rw [← hηdef]
    exact Finset.sum_nonneg fun k _ => by
      split_ifs
      exacts [hμ k, le_rfl]
  have hsplit : ∑ k, (if μ k ≤ c then μ k else 0) = 1 - η := by
    rw [← hμ1, ← hηdef, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : μ k ≤ c
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]
  obtain ⟨d, hd⟩ : ∃ d : κ → ℝ, d = fun k => if μ k ≤ c then μ k / (1 - η) else 0 := ⟨_, rfl⟩
  have hd0 : ∀ k, 0 ≤ d k := fun k => by
    rw [hd]
    dsimp only
    split_ifs
    · exact div_nonneg (hμ k) hs.le
    · exact le_rfl
  have hω := posSemidef_mul_diagonal_mul_conjTranspose U hμ
  have hΓ := posSemidef_mul_diagonal_mul_conjTranspose U hd0
  have hsumd : ∑ k, d k = 1 := by
    have h : ∑ k, d k = (∑ k, (if μ k ≤ c then μ k else 0)) / (1 - η) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hd]
      dsimp only
      split_ifs
      · rfl
      · rw [zero_div]
    rw [h, hsplit, div_self hs.ne']
  have htrΓ : (U * diagonal (fun k => (d k : ℂ)) * Uᴴ).trace.re = 1 := by
    rw [trace_mul_diagonal_mul_conjTranspose hU, hsumd]
  have htrω : (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ).trace.re = 1 := by
    rw [trace_mul_diagonal_mul_conjTranspose hU, hμ1]
  have hlam : lamMax (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) ≤ c / (1 - η) := by
    rw [lamMax_le_iff hΓ.1]
    have hdiag : diagonal (fun k => ((c / (1 - η) - d k : ℝ) : ℂ)) =
        (c / (1 - η)) • (1 : Matrix κ κ ℂ) - diagonal (fun k => (d k : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [Complex.real_smul]
      · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    have e : (c / (1 - η)) • (1 : Matrix ι ι ℂ) - U * diagonal (fun k => (d k : ℂ)) * Uᴴ =
        (c / (1 - η)) • (1 - U * Uᴴ) +
          U * diagonal (fun k => ((c / (1 - η) - d k : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, smul_sub]
      abel
    rw [e]
    refine ((posSemidef_one_sub_mul_conjTranspose_of_isometry hU).smul
      (div_nonneg hc hs.le)).add (posSemidef_mul_diagonal_mul_conjTranspose U fun k => ?_)
    rw [hd]
    dsimp only
    split_ifs with h
    · rw [sub_nonneg]
      exact div_le_div_of_nonneg_right h hs.le
    · rw [sub_zero]
      exact div_nonneg hc hs.le
  have hPeq : purifiedDistance (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ)
      (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) = Real.sqrt η := by
    have hsqω : CFC.sqrt (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) =
        U * diagonal (fun k => (Real.sqrt (μ k) : ℂ)) * Uᴴ := by
      rw [sqrt_eq_cfc hω]
      exact cfc_isometry hU μ hω.1 Real.sqrt_zero
    have hsqΓ : CFC.sqrt (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) =
        U * diagonal (fun k => (Real.sqrt (d k) : ℂ)) * Uᴴ := by
      rw [sqrt_eq_cfc hΓ]
      exact cfc_isometry hU d hΓ.1 Real.sqrt_zero
    have hprod : U * diagonal (fun k => (Real.sqrt (μ k) : ℂ)) * Uᴴ *
        (U * diagonal (fun k => (Real.sqrt (d k) : ℂ)) * Uᴴ) =
        U * diagonal (fun k => ((Real.sqrt (μ k) * Real.sqrt (d k) : ℝ) : ℂ)) * Uᴴ := by
      calc U * diagonal (fun k => (Real.sqrt (μ k) : ℂ)) * Uᴴ *
            (U * diagonal (fun k => (Real.sqrt (d k) : ℂ)) * Uᴴ) =
            U * (diagonal (fun k => (Real.sqrt (μ k) : ℂ)) * (Uᴴ * U) *
              diagonal (fun k => (Real.sqrt (d k) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun k => ((Real.sqrt (μ k) * Real.sqrt (d k) : ℝ) : ℂ)) * Uᴴ := by
            rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
            push_cast
            rfl
    have hP := posSemidef_mul_diagonal_mul_conjTranspose U
      (fun k => mul_nonneg (Real.sqrt_nonneg (μ k)) (Real.sqrt_nonneg (d k)))
    have hsum : ∑ k, Real.sqrt (μ k) * Real.sqrt (d k) = Real.sqrt (1 - η) := by
      have h : ∀ k, Real.sqrt (μ k) * Real.sqrt (d k) =
          (if μ k ≤ c then μ k else 0) / Real.sqrt (1 - η) := fun k => by
        rw [hd]
        dsimp only
        split_ifs
        · rw [Real.sqrt_div (hμ k), ← mul_div_assoc, Real.mul_self_sqrt (hμ k)]
        · rw [Real.sqrt_zero, mul_zero, zero_div]
      rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.sum_div, hsplit, Real.div_sqrt]
    unfold purifiedDistance fidelity
    rw [hsqω, hsqΓ, hprod, traceNorm_of_posSemidef hP, htrω, htrΓ,
      trace_mul_diagonal_mul_conjTranspose hU, sub_self, zero_mul, Real.sqrt_zero, add_zero, hsum,
      Real.sq_sqrt hs.le, sub_sub_cancel]
  have hdiffeq : U * diagonal (fun k => (μ k : ℂ)) * Uᴴ - U * diagonal (fun k => (d k : ℂ)) * Uᴴ =
      U * diagonal (fun k => ((μ k - d k : ℝ) : ℂ)) * Uᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    simp only [Complex.ofReal_sub]
  have hHerm : (U * diagonal (fun k => ((μ k - d k : ℝ) : ℂ)) * Uᴴ).IsHermitian :=
    hdiffeq ▸ hω.1.sub hΓ.1
  have htn : traceNorm (U * diagonal (fun k => ((μ k - d k : ℝ) : ℂ)) * Uᴴ) =
      ∑ k, |μ k - d k| := by
    rw [traceNorm_of_isHermitian hHerm, sum_eigenvalues_eq_re_trace hHerm (fun x => |x|),
      cfc_isometry hU (fun k => μ k - d k) hHerm (f := fun x => |x|) abs_zero,
      trace_mul_diagonal_mul_conjTranspose hU]
  have habs : ∀ k, |μ k - d k| =
      (if c < μ k then μ k else 0) + (if μ k ≤ c then μ k else 0) * (η / (1 - η)) := fun k => by
    rw [hd]
    dsimp only
    by_cases h : μ k ≤ c
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), ite_eq_left h, zero_add]
      have hle : μ k ≤ μ k / (1 - η) := by
        rw [le_div_iff₀ hs]
        nlinarith [mul_nonneg (hμ k) hη0]
      have hinv : (1 - η) * (1 - η)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
      rw [abs_of_nonpos (by linarith), div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (μ k) * hinv
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h), ite_eq_right h, zero_mul, add_zero, sub_zero,
        abs_of_nonneg (hμ k)]
  have hΔeq : traceDistance (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ)
      (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) = η := by
    have hdiv : η / (1 - η) * (1 - η) = η := div_mul_cancel₀ η hs.ne'
    rw [traceDistance, hdiffeq, htn, Finset.sum_congr rfl fun k _ => habs k,
      Finset.sum_add_distrib, ← Finset.sum_mul, hηdef, hsplit, htrω, htrΓ, sub_self, abs_zero]
    linear_combination hdiv / 2
  exact ⟨U * diagonal (fun k => (d k : ℂ)) * Uᴴ, hΓ,
    by rw [trace_eq_ofReal hΓ, htrΓ, Complex.ofReal_one], hlam, hPeq, hΔeq⟩

end P0009Marginal
