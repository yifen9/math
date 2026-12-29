module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

theorem pure_typicality (Λ : Type) [Fintype Λ] [DecidableEq Λ] (X : Λ → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ψ : Cfg X → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (L : Finset (Finset Λ)) (hL : ∀ S ∈ L, ∀ T ∈ L, ¬ Crossing S T)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ φ : Cfg (fun i => Fin n → X i) → ℂ, star φ ⬝ᵥ φ = 1 ∧
        traceNorm (vecMulVec φ (star φ) - tensorPow X n (vecMulVec ψ (star ψ))) ≤ ε ∧
        ∀ T ∈ L, (marginal (fun i => Fin n → X i) T (vecMulVec φ (star φ)) *
            marginal (fun i => Fin n → X i) T (vecMulVec φ (star φ))).trace.re ≤
          (2 : ℝ) ^ (-((n : ℝ) *
            (entropyOf (marginal X T (vecMulVec ψ (star ψ))) / Real.log 2 - δ))) := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = vecMulVec ψ (star ψ) := ⟨_, rfl⟩
  rw [← hρdef]
  have hρ : ρ.PosSemidef := by
    rw [hρdef]
    exact posSemidef_vecMulVec_self_star ψ
  have hρ1 : ρ.trace = 1 := by rw [hρdef, trace_vecMulVec_star, hψ]
  have hρre : ρ.trace.re = 1 := by rw [hρ1, Complex.one_re]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d = δ * Real.log 2 / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    positivity
  obtain ⟨p, hp⟩ : ∃ p, p = min ε 1 / 4 := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    positivity
  have hp1 : p ≤ 1 / 4 := by
    rw [hp]
    linarith [min_le_right ε 1]
  obtain ⟨η, hη⟩ : ∃ η, η = (p / (L.card + 1)) ^ 2 / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hmarg : ∀ T : Finset Λ, (marginal X T ρ).PosSemidef := fun T => posSemidef_marginal X T hρ
  have htail := fun T : Finset Λ => tail_bound (hmarg T).1.eigenvalues
    (fun j => (hmarg T).eigenvalues_nonneg j)
    (by rw [sum_eigenvalues_eq, trace_marginal, hρre]) hd0
  choose t ht0 htail using htail
  refine ⟨L.sup (fun T => ⌈-Real.log η / t T⌉₊) ⊔ ⌈Real.log 2 / d⌉₊, fun n hn => ?_⟩
  have hnd : Real.log 2 ≤ n * d := by
    have h1 : ⌈Real.log 2 / d⌉₊ ≤ n := le_trans le_sup_right hn
    have h2 := (Nat.le_ceil (Real.log 2 / d)).trans (Nat.cast_le.mpr h1)
    rwa [div_le_iff₀ hd0] at h2
  have hnT : ∀ T ∈ L, Real.exp (-(n * t T)) ≤ η := by
    intro T hT
    have h1 : ⌈-Real.log η / t T⌉₊ ≤ n :=
      le_trans (Finset.le_sup (f := fun T => ⌈-Real.log η / t T⌉₊) hT) (le_trans le_sup_left hn)
    have h2 := (Nat.le_ceil (-Real.log η / t T)).trans (Nat.cast_le.mpr h1)
    rw [div_le_iff₀ (ht0 T)] at h2
    calc Real.exp (-(n * t T)) ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr (by linarith)
      _ = η := Real.exp_log hη0
  have hR := tensorPow_eq X n hρ.1
  have hW := copyBasis_conjTranspose_mul (Equiv.piComm (fun (i : Λ) (_ : Fin n) => X i))
    (eigenvectorUnitary_conjTranspose_mul hρ.1)
  have hRpos : (tensorPow X n ρ).PosSemidef := by
    rw [hR]
    exact posSemidef_mul_diagonal_mul_conjTranspose _ fun J =>
      Finset.prod_nonneg fun k _ => hρ.eigenvalues_nonneg (J k)
  have hRtr : (tensorPow X n ρ).trace.re = 1 := by
    rw [hR, trace_mul_diagonal_mul_conjTranspose hW, sum_prod_eq_pow, sum_eigenvalues_eq, hρre,
      one_pow]
  have hRsub : Subnormalised (tensorPow X n ρ) := ⟨hRpos, hRtr.le⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Cfg (fun i => Fin n → X i) → ℂ,
      Φ = fun x => ∏ k, ψ (fun i => x i k) := ⟨_, rfl⟩
  have hΦρ : tensorPow X n ρ = vecMulVec Φ (star Φ) := by
    ext x y
    rw [hρdef, hΦ]
    simp only [tensorPow, vecMulVec_apply, Pi.star_apply, Finset.prod_mul_distrib, star_prod]
  have hΦ1 : (star Φ ⬝ᵥ Φ).re = 1 := by
    rw [← trace_vecMulVec_star, ← hΦρ]
    exact hRtr
  obtain ⟨φ, hφ, hP, hS⟩ := pure_smoothing_bound Λ L hL (fun i => Fin n → X i) Φ hΦ1.le η hη0
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = vecMulVec φ (star φ) := ⟨_, rfl⟩
  rw [← hΦρ, ← hσdef] at hP hS
  have hσpos : σ.PosSemidef := by
    rw [hσdef]
    exact posSemidef_vecMulVec_self_star φ
  have hσtr : σ.trace.re ≤ 1 := by
    rw [hσdef, trace_vecMulVec_star]
    exact hφ.trans hΦ1.le
  have hσsub : Subnormalised σ := ⟨hσpos, hσtr⟩
  have hPp : purifiedDistance (tensorPow X n ρ) σ ≤ p := by
    refine hP.trans ?_
    have e : Real.sqrt (2 * η) = p / (L.card + 1) := by
      rw [hη, show 2 * ((p / (L.card + 1)) ^ 2 / 2) = (p / (L.card + 1)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hΔ := ((distance_comparison _ _ σ hRsub hσsub).1).trans hPp
  rw [traceDistance, hRtr] at hΔ
  have hnorm := traceNorm_nonneg (tensorPow X n ρ - σ)
  have habs := abs_nonneg (1 - σ.trace.re)
  have htσ : 1 - 2 * p ≤ σ.trace.re := by linarith [le_abs_self (1 - σ.trace.re)]
  obtain ⟨s, hs⟩ : ∃ s, s = σ.trace.re := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by
    rw [hs]
    exact hσtr
  have hsq : ((Real.sqrt (1 / s) : ℝ) : ℂ) * ((Real.sqrt (1 / s) : ℝ) : ℂ) = ((1 / s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hΨ : vecMulVec (((Real.sqrt (1 / s) : ℝ) : ℂ) • φ) (star (((Real.sqrt (1 / s) : ℝ) : ℂ) • φ))
      = (1 / s) • σ := by
    rw [hσdef]
    ext x y
    simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
      Matrix.smul_apply, Complex.star_def, Complex.conj_ofReal]
    rw [Complex.real_smul, ← hsq]
    ring
  refine ⟨((Real.sqrt (1 / s) : ℝ) : ℂ) • φ, ?_, ?_, fun T hT => ?_⟩
  · rw [← trace_vecMulVec_star, hΨ]
    rw [trace_smul, trace_eq_ofReal hσpos, ← hs, Complex.real_smul, ← Complex.ofReal_mul,
      one_div_mul_cancel hs0.ne', Complex.ofReal_one]
  · rw [hΨ]
    have e : (1 / s) • σ - tensorPow X n ρ = (1 / s - 1) • σ + (σ - tensorPow X n ρ) := by
      rw [sub_smul, one_smul]
      abel
    have hpos : ((1 / s - 1) • σ).PosSemidef :=
      hσpos.smul (sub_nonneg.mpr ((one_le_div hs0).mpr hs1))
    rw [e]
    refine (traceNorm_add_le _ _).trans ?_
    rw [traceNorm_of_posSemidef hpos, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← hs,
      traceNorm_sub_comm]
    have e2 : (1 / s - 1) * s = 1 - s := by field_simp
    rw [e2]
    have hmin : min ε 1 = 4 * p := by rw [hp]; ring
    linarith [min_le_left ε 1]
  · rw [hΨ]
    have hMT := hmarg T
    obtain ⟨Γ, hΓ, hΓc, hΓd⟩ := exists_truncation _ (copyBasis_conjTranspose_mul
      (Equiv.piComm (fun (i : {i // i ∈ T}) (_ : Fin n) => X i))
      (eigenvectorUnitary_conjTranspose_mul hMT.1))
      (fun J => ∏ k, hMT.1.eigenvalues (J k))
      (fun J => Finset.prod_nonneg fun k _ => hMT.eigenvalues_nonneg (J k))
      (by simp only [sum_prod_eq_pow, sum_eigenvalues_eq, trace_marginal, hρre, one_pow, le_refl])
      (Real.exp_pos (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d)))).le
    have hΓball : traceDistance (marginal (fun i => Fin n → X i) T (tensorPow X n ρ)) Γ ≤ η := by
      rw [marginal_tensorPow_eq X T n hMT.1]
      exact hΓd.trans ((htail T n).trans (hnT T hT))
    have hσT := posSemidef_marginal (fun i => Fin n → X i) T hσpos
    have hlow : minEntropy Γ ≤ minEntropy (marginal (fun i => Fin n → X i) T σ) :=
      le_trans (by unfold smoothMinEntropyTrace; exact le_iSup₂_of_le Γ ⟨hΓ, hΓball⟩ le_rfl)
        (hS T hT)
    have hlam := (minEntropy_le_iff hΓ.1 _).mp hlow
    have hpur : (marginal (fun i => Fin n → X i) T σ * marginal (fun i => Fin n → X i) T σ).trace.re
        ≤ Real.exp (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d))) * s := by
      rcases isEmpty_or_nonempty (CfgIn (fun i => Fin n → X i) T) with hι | hι
      · rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re]
        exact mul_nonneg (Real.exp_pos _).le hs0.le
      · have hc := (lamMax_le_iff hσT.1 _).mp (hlam.trans ((lamMax_le_iff hΓ.1.1 _).mpr hΓc))
        have h := re_trace_mul_self_le hσT hc
        rwa [trace_marginal, ← hs] at h
    rw [marginal_smul, re_trace_smul_mul_smul]
    have hent : entropyOf (marginal X T ρ) = ∑ j, Real.negMulLog (hMT.1.eigenvalues j) := by
      unfold entropyOf
      rw [dite_eq_left hMT.1]
    rw [hent]
    have hfin := two_mul_exp_le_rpow (n := n) (h := ∑ j, Real.negMulLog (hMT.1.eigenvalues j))
      (δ := δ) (by rw [← hd]; exact hnd)
    rw [← hd] at hfin
    have hexp := Real.exp_pos (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d)))
    have hs2 : 1 / 2 ≤ s := by linarith
    calc (1 / s) ^ 2 * (marginal (fun i => Fin n → X i) T σ *
          marginal (fun i => Fin n → X i) T σ).trace.re
        ≤ (1 / s) ^ 2 * (Real.exp (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d))) * s) :=
          mul_le_mul_of_nonneg_left hpur (by positivity)
      _ = Real.exp (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d))) / s := by
          field_simp
      _ ≤ 2 * Real.exp (-(n * (∑ j, Real.negMulLog (hMT.1.eigenvalues j) - d))) := by
          rw [div_le_iff₀ hs0]
          nlinarith
      _ ≤ _ := hfin


end P0009Marginal
