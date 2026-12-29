module

public import B0098

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements Filter
open scoped ComplexOrder MatrixOrder Topology

theorem smoothMinEntropyNormalised_le {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ)
    (ρ : Matrix ι ι ℂ) : smoothMinEntropyNormalised ε ρ ≤ smoothMinEntropy ε ρ :=
  iSup₂_mono' fun τ h => ⟨τ, ⟨⟨h.1, h.2.1.le⟩, h.2.2⟩, le_rfl⟩

theorem cor_df (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : threshold ε ≤ n)
    (σ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ)
    (hσ : Subnormalised σ)
    (hAB : smoothMinEntropy ε (pairMarginal B0031.Statements.cutAB (rhoPow n)) ≤
      minEntropy (pairMarginal B0031.Statements.cutAB σ))
    (hAC : smoothMinEntropy ε (pairMarginal B0031.Statements.cutAC (rhoPow n)) ≤
      minEntropy (pairMarginal B0031.Statements.cutAC σ)) :
    fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) ∧
      Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n) σ ∧
      1 - Real.exp (-(n : ℝ) / 2000000) ≤ traceDistance (rhoPow n) σ :=
  witness_four_parties ε hε n hn σ hσ ((smoothMinEntropyNormalised_le ε _).trans hAB)
    ((smoothMinEntropyNormalised_le ε _).trans hAC)

theorem cor_mixed (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : threshold ε ≤ n)
    (σ : Matrix (Fin n → Config3) (Fin n → Config3) ℂ) (hσ : Subnormalised σ)
    (hAB : smoothMinEntropy ε (marginal3 cut3AB (traceD (rhoPow n))) ≤
      minEntropy (marginal3 cut3AB σ))
    (hAC : smoothMinEntropy ε (marginal3 cut3AC (traceD (rhoPow n))) ≤
      minEntropy (marginal3 cut3AC σ)) :
    fidelity (traceD (rhoPow n)) σ ≤ Real.exp (-(n : ℝ) / 4000000) ∧
      Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (traceD (rhoPow n)) σ ∧
      1 - Real.exp (-(n : ℝ) / 4000000) ≤ traceDistance (traceD (rhoPow n)) σ :=
  witness_three_parties ε hε n hn σ hσ ((smoothMinEntropyNormalised_le ε _).trans hAB)
    ((smoothMinEntropyNormalised_le ε _).trans hAC)

theorem lt_sqrt_of_log_lt {γ : ℝ} {n : ℕ} (hγ0 : 0 ≤ γ) (hγ : γ < 1)
    (hn : 2000000 * Real.log (1 / (1 - γ ^ 2)) < n) :
    γ < Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) := by
  have h1 : 0 < 1 - γ ^ 2 := by nlinarith
  rw [one_div, Real.log_inv] at hn
  have h2 : Real.exp (-(n : ℝ) / 2000000) < 1 - γ ^ 2 :=
    calc Real.exp (-(n : ℝ) / 2000000) < Real.exp (Real.log (1 - γ ^ 2)) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = 1 - γ ^ 2 := Real.exp_log h1
  calc γ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq hγ0).symm
    _ < Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem not_le_of_log_lt {γ P : ℝ} {n : ℕ} (hγ : γ < 1)
    (hn : 2000000 * Real.log (1 / (1 - γ ^ 2)) < n)
    (hP : Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ P) : ¬ P ≤ γ := by
  intro h
  by_cases hγ0 : 0 ≤ γ
  · linarith [lt_sqrt_of_log_lt hγ0 hγ hn]
  · linarith [Real.sqrt_nonneg (1 - Real.exp (-(n : ℝ) / 2000000))]

theorem cor_df_excl (ε γ : ℝ) (hε : 0 < ε) (hγ : γ < 1) (n : ℕ) (hn0 : threshold ε ≤ n)
    (hn : 2000000 * Real.log (1 / (1 - γ ^ 2)) < n)
    (σ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ)
    (hσ : Subnormalised σ) (hP : purifiedDistance (rhoPow n) σ ≤ γ) :
    ¬ (smoothMinEntropy ε (pairMarginal B0031.Statements.cutAB (rhoPow n)) ≤
        minEntropy (pairMarginal B0031.Statements.cutAB σ) ∧
      smoothMinEntropy ε (pairMarginal B0031.Statements.cutAC (rhoPow n)) ≤
        minEntropy (pairMarginal B0031.Statements.cutAC σ)) := fun h =>
  not_le_of_log_lt hγ hn (cor_df ε hε n hn0 σ hσ h.1 h.2).2.1 hP

theorem cor_mixed_excl (ε γ : ℝ) (hε : 0 < ε) (hγ : γ < 1) (n : ℕ) (hn0 : threshold ε ≤ n)
    (hn : 2000000 * Real.log (1 / (1 - γ ^ 2)) < n)
    (σ : Matrix (Fin n → Config3) (Fin n → Config3) ℂ) (hσ : Subnormalised σ)
    (hP : purifiedDistance (traceD (rhoPow n)) σ ≤ γ) :
    ¬ (smoothMinEntropy ε (marginal3 cut3AB (traceD (rhoPow n))) ≤
        minEntropy (marginal3 cut3AB σ) ∧
      smoothMinEntropy ε (marginal3 cut3AC (traceD (rhoPow n))) ≤
        minEntropy (marginal3 cut3AC σ)) := fun h =>
  not_le_of_log_lt hγ hn (cor_mixed ε hε n hn0 σ hσ h.1 h.2).2.1 hP

theorem purity_cap_of_log {n : ℕ} {μ δ : ℝ} (hμ : μ < 1)
    (hn : 2 * Real.log (1 / (1 - μ)) ≤ n * (1 / 1000 - δ * Real.log 2)) :
    (1 - μ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(n * ((Real.log 2 + Real.log 3 / 2) / Real.log 2 - δ))) ≤
      Real.exp (-(n * B0031.Statements.rate)) := by
  have hs : 0 < 1 - μ := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 - μ) ^ (-2 : ℤ) = Real.exp (-2 * Real.log (1 - μ)) := by
    rw [← Real.exp_log (zpow_pos hs (-2)), Real.log_zpow]
    norm_num
  have h2 : (2 : ℝ) ^ (-(n * ((Real.log 2 + Real.log 3 / 2) / Real.log 2 - δ))) =
      Real.exp (-(n * (Real.log 2 + Real.log 3 / 2)) + n * (δ * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    have hdiv : Real.log 2 * ((Real.log 2 + Real.log 3 / 2) / Real.log 2) =
        Real.log 2 + Real.log 3 / 2 := mul_div_cancel₀ _ hl2.ne'
    linear_combination (-(n : ℝ)) * hdiv
  have hlog : Real.log (1 / (1 - μ)) = -Real.log (1 - μ) := by rw [one_div, Real.log_inv]
  rw [hlog] at hn
  rw [h1, h2, ← Real.exp_add, B0031.Statements.rate]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [hn]

theorem overlap_le_of_log {n : ℕ} {μ δ : ℝ} (hμ : μ < 1)
    (hn : 2 * Real.log (1 / (1 - μ)) ≤ n * (1 / 1000 - δ * Real.log 2))
    {Ψ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ}
    (hΨ : Ψ.PosSemidef) (hAB : PurityBits (pairMarginal B0031.Statements.cutAB Ψ) μ δ)
    (hAC : PurityBits (pairMarginal B0031.Statements.cutAC Ψ) μ δ) :
    (star (B0031.Statements.statePow n) ⬝ᵥ (Ψ *ᵥ B0031.Statements.statePow n)).re ≤
      max 1 Ψ.trace.re * Real.exp (-(n : ℝ) / 2000000) := by
  have hb := purity_cap_of_log (n := n) hμ hn
  have ht1 : 1 ≤ max 1 Ψ.trace.re := le_max_left _ _
  have ht0 : 0 < max 1 Ψ.trace.re := by linarith
  have hΨ' : ((max 1 Ψ.trace.re)⁻¹ • Ψ).PosSemidef := hΨ.smul (inv_nonneg.mpr ht0.le)
  have htr' : ((max 1 Ψ.trace.re)⁻¹ • Ψ).trace.re ≤ 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_le_iff₀ ht0, mul_one]
    exact le_max_right _ _
  have hpur : ∀ e : B0031.Statements.Pair → B0031.Statements.Pair → B0031.Statements.Word,
      (e = B0031.Statements.cutAB ∨ e = B0031.Statements.cutAC) →
      PurityBits (pairMarginal e Ψ) μ δ →
      (pairMarginal e ((max 1 Ψ.trace.re)⁻¹ • Ψ) *
        pairMarginal e ((max 1 Ψ.trace.re)⁻¹ • Ψ)).trace.re ≤
          Real.exp (-(n * B0031.Statements.rate)) := by
    intro e he h
    have hM := (posSemidef_pairMarginal e he hΨ).1
    have h0 := re_trace_mul_nonneg hM hM
    rw [pairMarginal_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
      Complex.smul_re, smul_eq_mul]
    have hinv : (max 1 Ψ.trace.re)⁻¹ * (max 1 Ψ.trace.re)⁻¹ ≤ 1 := by
      have : (max 1 Ψ.trace.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
      nlinarith [inv_nonneg.mpr ht0.le]
    unfold PurityBits at h
    nlinarith [mul_le_mul_of_nonneg_right hinv h0]
  have hO := B0031.no_simultaneous_smoothing n _ hΨ' htr'
    (Or.inl ⟨hpur _ (Or.inl rfl) hAB, hpur _ (Or.inr rfl) hAC⟩)
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
    inv_mul_le_iff₀ ht0] at hO
  exact hO.2.2

theorem cor_dutil_log {n : ℕ} {μ δ : ℝ} (hμ : μ < 1)
    (hn : 2 * Real.log (1 / (1 - μ)) ≤ n * (1 / 1000 - δ * Real.log 2))
    (Ψ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ)
    (hΨ : Ψ.PosSemidef) (hAB : PurityBits (pairMarginal B0031.Statements.cutAB Ψ) μ δ)
    (hAC : PurityBits (pairMarginal B0031.Statements.cutAC Ψ) μ δ) :
    1 - max 1 Ψ.trace.re * Real.exp (-(n : ℝ) / 2000000) ≤ traceNorm (Ψ - rhoPow n) := by
  have hO := overlap_le_of_log hμ hn hΨ hAB hAC
  have h := ((rank_one_fidelity _ (B0031.Statements.statePow n) (statePow_unit n)).2 Ψ hΨ).1
  rw [rhoPow_eq]
  linarith

theorem cor_dutil_log_normalised {n : ℕ} {μ δ : ℝ} (hμ : μ < 1)
    (hn : 2 * Real.log (1 / (1 - μ)) ≤ n * (1 / 1000 - δ * Real.log 2))
    (Ψ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ)
    (hΨ : Ψ.PosSemidef) (htr : Ψ.trace = 1)
    (hAB : PurityBits (pairMarginal B0031.Statements.cutAB Ψ) μ δ)
    (hAC : PurityBits (pairMarginal B0031.Statements.cutAC Ψ) μ δ) :
    2 * (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ traceNorm (Ψ - rhoPow n) := by
  have hO := overlap_le_of_log hμ hn hΨ hAB hAC
  have hre : Ψ.trace.re = 1 := by rw [htr, Complex.one_re]
  rw [hre, max_self, one_mul] at hO
  have hsub : Subnormalised Ψ := ⟨hΨ, hre.le⟩
  have h := ((rank_one_fidelity _ (B0031.Statements.statePow n)
    (statePow_unit n)).1 Ψ hsub).2.2
  have hΔ : traceDistance (vecMulVec (B0031.Statements.statePow n)
      (star (B0031.Statements.statePow n))) Ψ =
      traceNorm (Ψ - vecMulVec (B0031.Statements.statePow n)
        (star (B0031.Statements.statePow n))) / 2 := by
    rw [traceDistance, traceNorm_sub_comm (vecMulVec (B0031.Statements.statePow n)
        (star (B0031.Statements.statePow n))) Ψ,
      ← rhoPow_eq, trace_rhoPow n, hre, Complex.one_re,
      sub_self, abs_zero, zero_div, add_zero]
  rw [rhoPow_eq]
  linarith

theorem log_condition_of_le {n : ℕ} {μ : ℝ}
    (hn : 4000 * max 0 (Real.log (1 / (1 - μ))) / (2 - Real.log 2) ≤ n) :
    2 * Real.log (1 / (1 - μ)) ≤ n * (1 / 1000 - 1 / 2000 * Real.log 2) := by
  have hpos : 0 < 2 - Real.log 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_iff₀ hpos] at hn
  have hm := le_max_right 0 (Real.log (1 / (1 - μ)))
  nlinarith

theorem log_condition_of_bits {n : ℕ} {μ δ : ℝ} (hδl : δ * Real.log 2 ≤ 1 / 2000)
    (hn : 4000 * Real.log (1 / (1 - μ)) ≤ n) :
    2 * Real.log (1 / (1 - μ)) ≤ n * (1 / 1000 - δ * Real.log 2) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hδl hn0]

theorem cor_dutil {n : ℕ} {μ : ℝ} (hμ : μ < 1)
    (hn : 4000 * max 0 (Real.log (1 / (1 - μ))) / (2 - Real.log 2) ≤ n)
    (Ψ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ)
    (hΨ : Ψ.PosSemidef)
    (hAB : PurityBits (pairMarginal B0031.Statements.cutAB Ψ) μ (1 / 2000))
    (hAC : PurityBits (pairMarginal B0031.Statements.cutAC Ψ) μ (1 / 2000)) :
    1 - max 1 Ψ.trace.re * Real.exp (-(n : ℝ) / 2000000) ≤ traceNorm (Ψ - rhoPow n) :=
  cor_dutil_log hμ (log_condition_of_le hn) Ψ hΨ hAB hAC

theorem cor_dutil_normalised {n : ℕ} {μ : ℝ} (hμ : μ < 1)
    (hn : 4000 * max 0 (Real.log (1 / (1 - μ))) / (2 - Real.log 2) ≤ n)
    (Ψ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ)
    (hΨ : Ψ.PosSemidef) (htr : Ψ.trace = 1)
    (hAB : PurityBits (pairMarginal B0031.Statements.cutAB Ψ) μ (1 / 2000))
    (hAC : PurityBits (pairMarginal B0031.Statements.cutAC Ψ) μ (1 / 2000)) :
    2 * (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ traceNorm (Ψ - rhoPow n) :=
  cor_dutil_log_normalised hμ (log_condition_of_le hn) Ψ hΨ htr hAB hAC

theorem cor_dutil_normalised_fails {ν μ : ℝ} (hν : ν < 2) (hμ : μ < 1) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      ∀ Ψ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ,
        Ψ.PosSemidef → Ψ.trace = 1 →
        PurityBits (pairMarginal B0031.Statements.cutAB Ψ) μ (1 / 2000) →
        PurityBits (pairMarginal B0031.Statements.cutAC Ψ) μ (1 / 2000) →
        ν < traceNorm (Ψ - rhoPow n) := by
  have hs : 0 < 1 - ν / 2 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max (N : ℝ) (max
    (4000 * max 0 (Real.log (1 / (1 - μ))) / (2 - Real.log 2))
    (-(2000000 * Real.log (1 - ν / 2)))))
  have h1 : (N : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have h2 : 4000 * max 0 (Real.log (1 / (1 - μ))) / (2 - Real.log 2) ≤ (M : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM.le
  have h3 : -(2000000 * Real.log (1 - ν / 2)) < M :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM
  refine ⟨M, by exact_mod_cast h1.le, fun Ψ hΨ htr hAB hAC => ?_⟩
  have hb := cor_dutil_normalised hμ h2 Ψ hΨ htr hAB hAC
  have he : Real.exp (-(M : ℝ) / 2000000) < 1 - ν / 2 :=
    calc Real.exp (-(M : ℝ) / 2000000) < Real.exp (Real.log (1 - ν / 2)) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = 1 - ν / 2 := Real.exp_log hs
  linarith

theorem cor_dutil_slacks :
    ¬ ∃ ν μ : ℝ → ℝ, Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ Tendsto μ (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ₁ : ℝ, 0 < δ₁ → ∀ δ₂ : ℝ, 0 < δ₂ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ Ψ : Matrix (Fin n → B0031.Statements.Word) (Fin n → B0031.Statements.Word) ℂ,
          Ψ.PosSemidef ∧ traceNorm (Ψ - rhoPow n) ≤ ν ε ∧
          PurityBits (pairMarginal B0031.Statements.cutAB Ψ) (μ ε) δ₁ ∧
          PurityBits (pairMarginal B0031.Statements.cutAC Ψ) (μ ε) δ₂ := by
  rintro ⟨ν, μ, hν, hμ, h⟩
  exact typicality_fails ⟨ν, μ, hν, hμ, fun ε hε δ hδ => h ε hε δ hδ δ hδ⟩

theorem lem_ext {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (ψ : ι × κ → ℂ) (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    ∃ σ' : Matrix (ι × κ) (ι × κ) ℂ, σ'.PosSemidef ∧
      (fun i i' => ∑ k, σ' (i, k) (i', k)) = σ ∧ σ'.trace = σ.trace ∧
      traceNorm (CFC.sqrt (Matrix.of fun i i' => ∑ k, ψ (i, k) * star (ψ (i', k))) *
          CFC.sqrt σ) ^ 2 ≤ (star ψ ⬝ᵥ (σ' *ᵥ ψ)).re := by
  obtain ⟨σ', h1, h2, h3⟩ := purification_lift ι κ ψ σ hσ
  refine ⟨σ', h1, h2, ?_, h3⟩
  rw [← h2]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

end P0009Marginal
