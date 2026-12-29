module

public import B0085
import Mathlib.Tactic.NoncommRing

public section

namespace P0009Chain

open Matrix B0085 B0085.Statements
open scoped ComplexOrder Kronecker

theorem chain_smoothing_slack (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (dE k : ℕ)
    (S : Fin k → Finset κ) (ε : ℝ) (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ)
    (ρ' : (j : Fin k) → Matrix (Fin dE × IdxIn d (S j)) (Fin dE × IdxIn d (S j)) ℂ)
    (μ : Fin k → Matrix (Fin dE) (Fin dE) ℂ) (h : Fin k → ℝ)
    (hS : Antitone S) (hε : 0 ≤ ε) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re = 1)
    (hρ' : ∀ j, (ρ' j).PosSemidef ∧ (ρ' j).trace.re ≤ 1 ∧
      purifiedDistance (marginalOn (S j) ρ) (ρ' j) ≤ ε)
    (hμ : ∀ j, (μ j).PosSemidef ∧ (μ j).trace.re ≤ 1 ∧
      (Real.exp (-(h j)) • (μ j ⊗ₖ (1 : Matrix (IdxIn d (S j)) (IdxIn d (S j)) ℂ)) -
        ρ' j).PosSemidef)
    (hslack : chainSlack ε k < 1) :
    ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
      purifiedDistance ρ σ ≤ chainSlack ε k ∧
      ∀ j, ((h j - Real.log k + 2 * Real.log (1 - chainSlack ε k) : ℝ) : EReal) ≤
        condMinEntropy (marginalOn (S j) σ) := by
  set e := fullEquiv (Fin dE) d with he
  set ρu := ρ.submatrix e e with hρudef
  have hρu : ρu.PosSemidef := (posSemidef_submatrix_equiv e).mpr hρ
  have hρu1 : ρu.trace.re = 1 := by rw [hρudef, trace_submatrix_equiv]; exact hρ1
  set W := ∑ j, μ j with hWdef
  have hW : W.PosSemidef := posSemidef_sum _ fun j _ => (hμ j).1
  set c : Fin k → ℝ := fun j => Real.exp (-(h j)) with hcdef
  have hc : ∀ j, 0 < c j := fun j => Real.exp_pos _
  have hDρ' : ∀ j, (boundOp S W c j - ρ' j).PosSemidef := by
    intro j
    have hWj : (W - μ j).PosSemidef := by
      have e1 : W - μ j = ∑ i ∈ Finset.univ.erase j, μ i := by
        rw [hWdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
      rw [e1]
      exact posSemidef_sum _ fun i _ => (hμ i).1
    have h1 := (posSemidef_kronecker_one (X := IdxIn d (S j)) hWj).smul (hc j).le
    rw [boundOp, kronecker_sub_eq (c j) W (μ j) (ρ' j)]
    exact h1.add (hμ j).2.2
  have hρ'u : ∀ j, (ρ' j).PosSemidef ∧ (ρ' j).trace.re ≤ 1 ∧
      purifiedDistance (partialTrace (Finset.subset_univ (S j)) ρu) (ρ' j) ≤ ε := by
    intro j
    rw [← marginalOn_eq_partialTrace]
    exact hρ' j
  set ek := chainSlack ε k with hek
  have hek0 : 0 ≤ ek := chainSlack_nonneg hε k
  have hdef := frobeniusNorm_chain_defect_le hS hρu hρu1 hW hc hε ρ' hρ'u hDρ' k le_rfl
  set A := hρu.1.cfc Real.sqrt with hA
  set G := chainProduct S W c ρu k with hG
  have hAA : A * Aᴴ = ρu := cfc_sqrt_mul_conjTranspose hρu
  have hA1 : frobeniusNorm A = 1 := frobeniusNorm_cfc_sqrt hρu hρu1
  have hGc := posSemidef_one_sub_chainProduct (S := S) (W := W) (c := c) hρu hW
    (fun j => (hc j).le) k
  have hAA1 : (Aᴴ * A).trace.re = 1 := by
    rw [← frobeniusNorm_sq_eq_re_trace, hA1, one_pow]
  have hre : 1 - ek ≤ (Aᴴ * (G * A)).trace.re := by
    have e1 : Aᴴ * (G * A) = Aᴴ * A - Aᴴ * ((1 - G) * A) := by noncomm_ring
    rw [e1, trace_sub, Complex.sub_re]
    have h2 := norm_trace_mul_le Aᴴ ((1 - G) * A)
    rw [frobeniusNorm_conjTranspose, hA1, one_mul] at h2
    have h3 := Complex.re_le_norm ((Aᴴ * ((1 - G) * A)).trace)
    linarith
  set τ := chainState S W c ρu k with hτ
  have hτGA : τ = (G * A) * (G * A)ᴴ := by
    have hτG : τ = G * ρu * Gᴴ := rfl
    rw [hτG, ← hAA, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hτpsd : τ.PosSemidef := posSemidef_chainState hρu k
  set t := τ.trace.re with ht
  have htGA : t = frobeniusNorm (G * A) ^ 2 := by
    rw [ht, hτGA, frobeniusNorm_sq_eq_re_trace']
  have ht1 : t ≤ 1 := by
    rw [htGA, ← hA1]
    have h1 := frobeniusNorm_mul_le_left hGc A
    nlinarith [frobeniusNorm_nonneg (G * A), frobeniusNorm_nonneg A]
  have hlow : 1 - ek ≤ frobeniusNorm (G * A) := by
    have h1 := norm_trace_mul_le Aᴴ (G * A)
    rw [frobeniusNorm_conjTranspose, hA1, one_mul] at h1
    exact hre.trans ((Complex.re_le_norm _).trans h1)
  have hek1 : 0 < 1 - ek := by linarith
  have htlow : (1 - ek) ^ 2 ≤ t := by
    rw [htGA]
    exact pow_le_pow_left₀ hek1.le hlow 2
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htlow
  set x := (Aᴴ * (G * A)).trace.re with hx
  have hdefsq : frobeniusNorm ((1 - G) * A) ^ 2 = 1 - 2 * x + t := by
    have e1 : (1 - G) * A = A - G * A := by rw [Matrix.sub_mul, Matrix.one_mul]
    have e2 : (A - G * A)ᴴ * (A - G * A) =
        Aᴴ * A - Aᴴ * (G * A) - (Aᴴ * (G * A))ᴴ + (G * A)ᴴ * (G * A) := by
      rw [conjTranspose_sub, conjTranspose_mul Aᴴ (G * A), conjTranspose_conjTranspose]
      noncomm_ring
    have e3 : ((Aᴴ * (G * A))ᴴ).trace.re = x := by
      rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]
    have e4 : ((G * A)ᴴ * (G * A)).trace.re = t := by
      rw [htGA, frobeniusNorm_sq_eq_re_trace]
    rw [e1, frobeniusNorm_sq_eq_re_trace, e2, trace_add, trace_sub, trace_sub, Complex.add_re,
      Complex.sub_re, Complex.sub_re, hAA1, e3, e4]
    ring
  have hx2 : 1 + t - ek ^ 2 ≤ 2 * x := by
    have h1 := pow_le_pow_left₀ (frobeniusNorm_nonneg _) hdef 2
    rw [hdefsq] at h1
    linarith
  have hek2 : ek ^ 2 < 1 := by nlinarith
  have hxsq : t * (1 - ek ^ 2) ≤ x ^ 2 := by
    have h0 : 0 ≤ (1 - ek ^ 2) + t := by linarith
    have h1 := pow_le_pow_left₀ h0 (by linarith : (1 - ek ^ 2) + t ≤ 2 * x) 2
    nlinarith [sq_nonneg ((1 - ek ^ 2) - t)]
  have hx0 : 0 ≤ x := by nlinarith
  set σu := (t⁻¹ : ℝ) • τ with hσu
  have hσupsd : σu.PosSemidef := hτpsd.smul (inv_nonneg.mpr ht0.le)
  have hσu1 : σu.trace.re = 1 := by
    rw [hσu, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← ht, inv_mul_cancel₀ ht0.ne']
  have hB : ((Real.sqrt t⁻¹ : ℝ) : ℂ) • (G * A) * (((Real.sqrt t⁻¹ : ℝ) : ℂ) • (G * A))ᴴ = σu := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr ht0.le), ← hτGA, hσu, ofReal_smul_eq]
  have hF : 1 - ek ^ 2 ≤ fidelity ρu σu ^ 2 := by
    have h1 := norm_trace_le_fidelity hρu hσupsd hAA hB
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    have h3 := Complex.re_le_norm (Aᴴ * (G * A)).trace
    have hs0 := Real.sqrt_nonneg t⁻¹
    have h4 : Real.sqrt t⁻¹ * x ≤ fidelity ρu σu :=
      (mul_le_mul_of_nonneg_left h3 hs0).trans h1
    have h5 := pow_le_pow_left₀ (mul_nonneg hs0 hx0) h4 2
    have h6 : (Real.sqrt t⁻¹ * x) ^ 2 = t⁻¹ * x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ht0.le)]
    have h7 : 1 - ek ^ 2 ≤ t⁻¹ * x ^ 2 := by
      rw [le_inv_mul_iff₀ ht0]
      exact hxsq
    linarith
  set σ := σu.submatrix e.symm e.symm with hσdef
  have hσe : σ.submatrix e e = σu := by
    rw [hσdef, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hσpsd : σ.PosSemidef := (posSemidef_submatrix_equiv e.symm).mpr hσupsd
  refine ⟨σ, hσpsd, ?_, ?_, ?_⟩
  · rw [hσdef, trace_submatrix_equiv]
    exact hσu1
  · rw [← purifiedDistance_submatrix e hρ hσpsd, hσe]
    exact purifiedDistance_le_of_fidelity hρu1 hek0 hF
  · intro j
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j.2
    have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hbound := posSemidef_boundOp_sub_chainState hS hρu hW hc k le_rfl j j.2
    rw [marginalOn_eq_partialTrace, hσe]
    have hlog : h j - Real.log k + 2 * Real.log (1 - ek) ≤ h j - Real.log k + Real.log t := by
      have h1 : 2 * Real.log (1 - ek) = Real.log ((1 - ek) ^ 2) := by
        rw [Real.log_pow]
        push_cast
        ring
      rw [h1]
      linarith [Real.log_le_log (by positivity) htlow]
    refine (EReal.coe_le_coe_iff.mpr hlog).trans (le_condMinEntropy ?_)
    refine ⟨((k : ℝ)⁻¹ : ℝ) • W, hW.smul (inv_nonneg.mpr hkr.le), ?_, ?_⟩
    · rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul, hWdef, trace_sum, Complex.re_sum]
      have h1 : ∑ i, (μ i).trace.re ≤ k := by
        calc ∑ i, (μ i).trace.re ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hμ i).2.1
          _ = k := by simp
      rw [inv_mul_le_iff₀ hkr, mul_one]
      exact h1
    · have hp : partialTrace (Finset.subset_univ (S j)) σu =
          t⁻¹ • partialTrace (Finset.subset_univ (S j)) τ := by
        rw [hσu, ← ofReal_smul_eq, partialTrace_smul, ofReal_smul_eq]
      have hcoef : Real.exp (-(h j - Real.log k + Real.log t)) * (k : ℝ)⁻¹ = t⁻¹ * c j := by
        rw [show -(h j - Real.log k + Real.log t) = -h j + Real.log k + -Real.log t by ring,
          Real.exp_add, Real.exp_add, Real.exp_log hkr, Real.exp_neg (Real.log t),
          Real.exp_log ht0]
        simp only [hcdef]
        calc Real.exp (-h j) * k * t⁻¹ * (k : ℝ)⁻¹ = Real.exp (-h j) * t⁻¹ * (k * (k : ℝ)⁻¹) := by
              ring
          _ = t⁻¹ * Real.exp (-h j) := by rw [mul_inv_cancel₀ hkr.ne', mul_one, mul_comm]
      have e1 : Real.exp (-(h j - Real.log k + Real.log t)) • ((((k : ℝ)⁻¹ : ℝ) • W) ⊗ₖ
          (1 : Matrix (IdxIn d (S j)) (IdxIn d (S j)) ℂ)) - partialTrace (Finset.subset_univ (S j))
            σu = t⁻¹ • (boundOp S W c j - partialTrace (Finset.subset_univ (S j)) τ) := by
        rw [hp, smul_kronecker, smul_smul, hcoef, boundOp, ofReal_smul_eq, smul_sub, smul_smul]
      rw [e1]
      exact hbound.smul (inv_nonneg.mpr ht0.le)

theorem slack_le_sqrt {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : e ≤ Real.sqrt (2 * e - e ^ 2) := by
  calc e = Real.sqrt (e ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (2 * e - e ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

end P0009Chain
