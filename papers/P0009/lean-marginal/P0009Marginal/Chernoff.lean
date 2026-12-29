module

public import P0009Marginal.Rate

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

theorem tail_bound_chernoff {ι : Type} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hμ1 : ∑ j, μ j = 1) (d s t : ℝ) (hs : 0 ≤ s)
    (ht : t ≤ -(s * (∑ j, Real.negMulLog (μ j) - d)) - Real.log (∑ j, μ j ^ (1 + s)))
    (n : ℕ) :
    ∑ J : Fin n → ι, (if Real.exp (-(n * (∑ j, Real.negMulLog (μ j) - d))) < ∏ k, μ (J k)
        then ∏ k, μ (J k) else 0) ≤ Real.exp (-(n * t)) := by
  obtain ⟨h, hh⟩ : ∃ h, h = ∑ j, Real.negMulLog (μ j) := ⟨_, rfl⟩
  rw [← hh] at ht ⊢
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ j, μ j * μ j ^ s := ⟨_, rfl⟩
  have hg' : ∑ j, μ j ^ (1 + s) = g := by
    rw [hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_add' (hμ j) (by linarith), Real.rpow_one]
  rw [hg'] at ht
  have hgpos : 0 < g := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < μ j := by
      by_contra hne
      have h0 : ∑ j, μ j ≤ 0 := Finset.sum_nonpos fun j _ => not_lt.mp fun hj => hne ⟨j, hj⟩
      linarith
    rw [hg]
    exact lt_of_lt_of_le (mul_pos hj (Real.rpow_pos_of_pos hj s))
      (Finset.single_le_sum (f := fun j => μ j * μ j ^ s)
        (fun i _ => mul_nonneg (hμ i) (Real.rpow_nonneg (hμ i) s)) (Finset.mem_univ j))
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(n * (h - d))) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact Real.exp_pos _
  have hterm : ∀ J : Fin n → ι, (if c < ∏ k, μ (J k) then ∏ k, μ (J k) else 0) ≤
      (∏ k, (μ (J k) * μ (J k) ^ s)) / c ^ s := by
    intro J
    have hP : 0 ≤ ∏ k, μ (J k) := Finset.prod_nonneg fun k _ => hμ (J k)
    have e : (∏ k, (μ (J k) * μ (J k) ^ s)) / c ^ s =
        (∏ k, μ (J k)) * ((∏ k, μ (J k)) / c) ^ s := by
      rw [Finset.prod_mul_distrib, prod_rpow_of_nonneg _ _ (fun k _ => hμ (J k)),
        Real.div_rpow hP hc0.le, mul_div_assoc]
    rw [e]
    split_ifs with hlt
    · have h1 : 1 ≤ (∏ k, μ (J k)) / c := (one_le_div hc0).mpr hlt.le
      exact le_mul_of_one_le_right hP (Real.one_le_rpow h1 hs)
    · exact mul_nonneg hP (Real.rpow_nonneg (div_nonneg hP hc0.le) s)
  have hsumJ : ∑ J : Fin n → ι, ∏ k, (μ (J k) * μ (J k) ^ s) = g ^ n := by
    rw [hg]
    exact sum_prod_eq_pow (fun j => μ j * μ j ^ s)
  have hgn : g ^ n = Real.exp (n * Real.log g) := by
    rw [Real.exp_nat_mul, Real.exp_log hgpos]
  have hcs : c ^ s = Real.exp (-(n * (h - d)) * s) := by
    rw [hc, Real.exp_mul]
  rw [← hc]
  calc ∑ J : Fin n → ι, (if c < ∏ k, μ (J k) then ∏ k, μ (J k) else 0)
      ≤ ∑ J : Fin n → ι, (∏ k, (μ (J k) * μ (J k) ^ s)) / c ^ s :=
        Finset.sum_le_sum fun J _ => hterm J
    _ = g ^ n / c ^ s := by rw [← Finset.sum_div, hsumJ]
    _ = Real.exp (n * Real.log g + n * (h - d) * s) := by
        rw [hgn, hcs, ← Real.exp_sub]
        congr 1
        ring
    _ ≤ Real.exp (-(n * t)) := by
        apply Real.exp_le_exp.mpr
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        have h3 : (n : ℝ) * (t + Real.log g + s * (h - d)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hn (by linarith)
        nlinarith [h3]

theorem laminar_typicality_chernoff (Λ : Type) [Fintype Λ] [DecidableEq Λ] (X : Λ → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (ρ : Matrix (Cfg X) (Cfg X) ℂ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (L : Finset (Finset Λ)) (hL : Laminar L)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ)
    (ht : ∀ T ∈ L, ∃ s : ℝ, 0 ≤ s ∧
      t < -(s * (entropyOf (marginal X T ρ) - δ * Real.log 2 / 2)) -
        Real.log (∑ j, (posSemidef_marginal X T hρ).1.eigenvalues j ^ (1 + s))) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Ψ : Matrix (Cfg fun i => Fin n → X i) (Cfg fun i => Fin n → X i) ℂ,
        Ψ.PosSemidef ∧ Ψ.trace = 1 ∧
        traceNorm (Ψ - tensorPow X n ρ) ≤ 2 * (L.card * Real.sqrt (2 * Real.exp (-(n * t)))) ∧
        ∀ T ∈ L, (marginal (fun i => Fin n → X i) T Ψ *
            marginal (fun i => Fin n → X i) T Ψ).trace.re ≤
          (2 : ℝ) ^ (-((n : ℝ) * (entropyOf (marginal X T ρ) / Real.log 2 - δ))) := by
  rcases le_or_gt t 0 with ht0 | ht0
  · obtain ⟨t', ht', N, hN⟩ := laminar_typicality_rate Λ X ρ hρ hρ1 L hL δ hδ
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨Ψ, hΨ, hΨ1, hΨn, hΨT⟩ := hN n hn
    refine ⟨Ψ, hΨ, hΨ1, hΨn.trans ?_, hΨT⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : Real.exp (-(n * t')) ≤ Real.exp (-(n * t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith)) (Nat.cast_nonneg _)) (by norm_num)
  have hρre : ρ.trace.re = 1 := by rw [hρ1, Complex.one_re]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d = δ * Real.log 2 / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    positivity
  have hmarg : ∀ T : Finset Λ, (marginal X T ρ).PosSemidef := fun T => posSemidef_marginal X T hρ
  have htail : ∀ T ∈ L, ∀ n : ℕ, ∑ J : Fin n → CfgIn X T,
      (if Real.exp (-(n * (∑ j, Real.negMulLog ((hmarg T).1.eigenvalues j) - d))) <
        ∏ k, (hmarg T).1.eigenvalues (J k) then ∏ k, (hmarg T).1.eigenvalues (J k) else 0) ≤
      Real.exp (-(n * t)) := by
    intro T hT n
    obtain ⟨s, hs, hts⟩ := ht T hT
    have hent : entropyOf (marginal X T ρ) =
        ∑ j, Real.negMulLog ((hmarg T).1.eigenvalues j) := by
      unfold entropyOf
      rw [dite_eq_left (hmarg T).1]
    rw [hent, ← hd] at hts
    exact tail_bound_chernoff _ (fun j => (hmarg T).eigenvalues_nonneg j)
      (by rw [sum_eigenvalues_eq, trace_marginal, hρre]) d s t hs hts.le n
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
  obtain ⟨N₁, hN₁⟩ := exists_nat_exp_le ht0 (div_pos (pow_pos hq0 2) two_pos)
  refine ⟨N₁ ⊔ ⌈Real.log 2 / d⌉₊, fun n hn => ?_⟩
  have hnd : Real.log 2 ≤ n * d := by
    have h1 : ⌈Real.log 2 / d⌉₊ ≤ n := le_trans le_sup_right hn
    have h2 := (Nat.le_ceil (Real.log 2 / d)).trans (Nat.cast_le.mpr h1)
    rwa [div_le_iff₀ hd0] at h2
  obtain ⟨η, hη⟩ : ∃ η, η = Real.exp (-(n * t)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact Real.exp_pos _
  obtain ⟨p, hp⟩ : ∃ p, p = L.card * Real.sqrt (2 * η) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    positivity
  have hp1 : p ≤ 1 / 4 := by
    have h1 : η ≤ q ^ 2 / 2 := by
      rw [hη, show -((n : ℝ) * t) = -(t * n) by ring]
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
      exact hΓd.trans ((htail T hT n).trans hη.ge)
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
