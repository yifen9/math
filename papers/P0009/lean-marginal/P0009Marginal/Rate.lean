module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

theorem laminar_typicality_rate (Λ : Type) [Fintype Λ] [DecidableEq Λ] (X : Λ → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ρ : Matrix (Cfg X) (Cfg X) ℂ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (L : Finset (Finset Λ)) (hL : Laminar L)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Ψ : Matrix (Cfg fun i => Fin n → X i) (Cfg fun i => Fin n → X i) ℂ,
        Ψ.PosSemidef ∧ Ψ.trace = 1 ∧
        traceNorm (Ψ - tensorPow X n ρ) ≤ 2 * (L.card * Real.sqrt (2 * Real.exp (-(n * t)))) ∧
        ∀ T ∈ L, (marginal (fun i => Fin n → X i) T Ψ *
            marginal (fun i => Fin n → X i) T Ψ).trace.re ≤
          (2 : ℝ) ^ (-((n : ℝ) * (entropyOf (marginal X T ρ) / Real.log 2 - δ))) := by
  have hρre : ρ.trace.re = 1 := by rw [hρ1, Complex.one_re]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d = δ * Real.log 2 / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    positivity
  have hmarg : ∀ T : Finset Λ, (marginal X T ρ).PosSemidef := fun T => posSemidef_marginal X T hρ
  have htail := fun T : Finset Λ => tail_bound (hmarg T).1.eigenvalues
    (fun j => (hmarg T).eigenvalues_nonneg j)
    (by rw [sum_eigenvalues_eq, trace_marginal, hρre]) hd0
  choose t ht0 htail using htail
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = if h : L.Nonempty then L.inf' h t else 1 := ⟨_, rfl⟩
  have ht₀pos : 0 < t₀ := by
    rw [ht₀]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun T _ => ht0 T
    · exact one_pos
  have ht₀le : ∀ T ∈ L, t₀ ≤ t T := fun T hT => by
    rw [ht₀]
    split_ifs with h
    · exact Finset.inf'_le t hT
    · exact absurd (⟨T, hT⟩ : L.Nonempty) h
  refine ⟨t₀, ht₀pos, ?_⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = L.card := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact Nat.cast_nonneg _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / (4 * (c + 1)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  have hcq : c * q ≤ 1 / 4 := by
    rw [hq, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_exp_le ht₀pos (div_pos (pow_pos hq0 2) two_pos)
  refine ⟨N₁ ⊔ ⌈Real.log 2 / d⌉₊, fun n hn => ?_⟩
  have hnd : Real.log 2 ≤ n * d := by
    have h1 : ⌈Real.log 2 / d⌉₊ ≤ n := le_trans le_sup_right hn
    have h2 := (Nat.le_ceil (Real.log 2 / d)).trans (Nat.cast_le.mpr h1)
    rwa [div_le_iff₀ hd0] at h2
  obtain ⟨η, hη⟩ : ∃ η, η = Real.exp (-(n * t₀)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact Real.exp_pos _
  have hnT : ∀ T ∈ L, Real.exp (-(n * t T)) ≤ η := by
    intro T hT
    rw [hη]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (ht₀le T hT)
      (Nat.cast_nonneg n)))
  obtain ⟨p, hp⟩ : ∃ p, p = L.card * Real.sqrt (2 * η) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    positivity
  have hp1 : p ≤ 1 / 4 := by
    have h1 : η ≤ q ^ 2 / 2 := by
      rw [hη, show -((n : ℝ) * t₀) = -(t₀ * n) by ring]
      exact hN₁ n (le_trans le_sup_left hn)
    have h2 : Real.sqrt (2 * η) ≤ q :=
      calc Real.sqrt (2 * η) ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = q := Real.sqrt_sq hq0.le
    rw [hp, ← hcdef]
    exact (mul_le_mul_of_nonneg_left h2 hc0).trans hcq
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
  obtain ⟨N, hN, hP, hS⟩ := laminar_smoothing_bound Λ L hL (fun i => Fin n → X i)
    (tensorPow X n ρ) hRsub η hη0
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = N * tensorPow X n ρ * Nᴴ := ⟨_, rfl⟩
  rw [← hσdef] at hP hS
  have hσpos : σ.PosSemidef := by
    rw [hσdef]
    exact hRpos.mul_mul_conjTranspose_same N
  have hσtr : σ.trace.re ≤ 1 := by
    rw [hσdef, trace_mul_cycle]
    exact (re_trace_mul_le hN hRpos).trans hRtr.le
  have hσsub : Subnormalised σ := ⟨hσpos, hσtr⟩
  have hPp : purifiedDistance (tensorPow X n ρ) σ ≤ p := by
    rw [hp]
    exact hP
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
  refine ⟨(1 / s) • σ, hσpos.smul (by positivity), ?_, ?_, fun T hT => ?_⟩
  · rw [trace_smul, trace_eq_ofReal hσpos, ← hs, Complex.real_smul, ← Complex.ofReal_mul,
      one_div_mul_cancel hs0.ne', Complex.ofReal_one]
  · have e : (1 / s) • σ - tensorPow X n ρ = (1 / s - 1) • σ + (σ - tensorPow X n ρ) := by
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
    rw [← hη, ← hp]
    linarith [le_abs_self (1 - σ.trace.re)]
  · have hMT := hmarg T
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
