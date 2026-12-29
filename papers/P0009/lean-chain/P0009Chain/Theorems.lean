module

public import B0085

public section

namespace P0009Chain

open Matrix B0085 B0085.Statements B0031.Statements B0048.Statements Filter
open scoped ComplexOrder Kronecker Topology

theorem thm_cond_fidelity : FidelityBoundOfSmoothedEntropies := B0085.R0189

theorem thm_chain_smoothing : ChainSmoothing := B0085.R0190

theorem thm_chain : ChainClassification := B0085.R0191

theorem thm_chain_strong (κ : Type) [Fintype κ] [DecidableEq κ] (F : Finset (Finset κ))
    (normalized : Bool) :
    IsChain (· ⊆ ·) (F : Set (Finset κ)) ↔ SimultaneousSmoothing κ F normalized :=
  (B0085.R0191 κ F normalized).1

theorem thm_chain_weak (κ : Type) [Fintype κ] [DecidableEq κ] (F : Finset (Finset κ))
    (normalized : Bool) :
    IsChain (· ⊆ ·) (F : Set (Finset κ)) ↔ WeakSimultaneousSmoothing κ F normalized :=
  (B0085.R0191 κ F normalized).2

theorem cor_cond_distance (normalized : Bool) (ε L : ℝ) (n : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn : 2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) ≤ n)
    (hL : 2000 * (L + if normalized then Real.log 2 else 0) ≤ n)
    (σ : Matrix (BitTriple n) (BitTriple n) ℂ) (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hAB : smoothMinEntropy normalized ε (marginalAB (rhoPow n)) - (L : EReal) ≤
      condMinEntropy (marginalAB σ))
    (hAC : smoothMinEntropy normalized ε (marginalAC (rhoPow n)) - (L : EReal) ≤
      condMinEntropy (marginalAC σ)) :
    Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n) σ := by
  have hF := B0085.R0189 normalized ε L n hε0 hε1 hn hL σ hσ htr hAB hAC
  rw [purifiedDistance_eq_of_trace (trace_rhoPow n)]
  apply Real.sqrt_le_sqrt
  have h1 := pow_le_pow_left₀ (fidelity_nonneg (posSemidef_rhoPow n) hσ) hF 2
  rw [exp_quarter_sq] at h1
  linarith

theorem cor_two_senders (normalized : Bool) (ε γ : ℝ) (L : ℕ → ℝ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hγ : γ < 1)
    (hL : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2000 * (L n + if normalized then Real.log 2 else 0) ≤ n)
    (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2000 * (L n + if normalized then Real.log 2 else 0) ≤ n ∧
      ∀ σ : Matrix (BitTriple n) (BitTriple n) ℂ, σ.PosSemidef → σ.trace.re ≤ 1 →
        purifiedDistance (rhoPow n) σ ≤ γ →
        ¬ (smoothMinEntropy normalized ε (marginalAB (rhoPow n)) - (L n : EReal) ≤
            condMinEntropy (marginalAB σ) ∧
          smoothMinEntropy normalized ε (marginalAC (rhoPow n)) - (L n : EReal) ≤
            condMinEntropy (marginalAC σ)) := by
  set g := max γ 0
  have hg1 : g < 1 := max_lt hγ one_pos
  have hg0 : 0 ≤ g := le_max_right _ _
  have hg2 : 0 < 1 - g ^ 2 := by nlinarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2))
    (2000000 * Real.log (1 / (1 - g ^ 2))))
  obtain ⟨n, hNn, hLn⟩ := hL (max N M)
  have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N M).trans hNn)
  refine ⟨n, (le_max_left N M).trans hNn, hLn, ?_⟩
  rintro σ hσ htr hP ⟨hAB, hAC⟩
  have hn1 : 2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) ≤ n :=
    ((le_max_left _ _).trans hM.le).trans hMn
  have hn3 : 2000000 * Real.log (1 / (1 - g ^ 2)) < n :=
    ((le_max_right _ _).trans_lt hM).trans_le hMn
  have hexp : Real.exp (-(n : ℝ) / 2000000) < 1 - g ^ 2 := by
    rw [← Real.exp_log hg2]
    apply Real.exp_lt_exp.mpr
    have e : Real.log (1 - g ^ 2) = -Real.log (1 / (1 - g ^ 2)) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [e]
    linarith
  have hlow := cor_cond_distance normalized ε (L n) n hε0 hε1 hn1 hLn σ hσ htr hAB hAC
  have hgl : g < Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) := by
    rw [← Real.sqrt_sq hg0]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hγg : γ ≤ g := le_max_left _ _
  linarith

theorem cor_cond_rate (n : ℕ) (σ : Matrix (BitTriple n) (BitTriple n) ℂ) (hσ : σ.PosSemidef)
    (htr : σ.trace.re ≤ 1)
    (hAB : ((n * conditionalRate : ℝ) : EReal) ≤ condMinEntropy (marginalAB σ))
    (hAC : ((n * conditionalRate : ℝ) : EReal) ≤ condMinEntropy (marginalAC σ)) :
    fidelity (rhoPow n) σ ≤ Real.exp (-(n : ℝ) / 4000000) := by
  have key : ∀ η : ℝ, 0 < η →
      Real.exp (-η) * fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) := by
    intro η hη
    obtain ⟨μ, hμ, hμtr, hμpos⟩ := mem_minEntropyFeasible_of_le_condMinEntropy hAB hη
    obtain ⟨μ', hμ', hμ'tr, hμ'pos⟩ := mem_minEntropyFeasible_of_le_condMinEntropy hAC hη
    have he := Real.exp_pos (-η)
    have e : ∀ M : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ,
        ∀ ν : Matrix (Bits n) (Bits n) ℂ,
        Real.exp (-η) • (Real.exp (-(n * conditionalRate - η)) •
          (ν ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) - M) =
        Real.exp (-(n * conditionalRate)) • (ν ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) -
          Real.exp (-η) • M := by
      intro M ν
      rw [smul_sub, smul_smul, ← Real.exp_add,
        show -η + -(n * conditionalRate - η) = -(n * conditionalRate) by ring]
    refine fidelity_sq_le_of_minEntropy_bounds hσ he ?_ hμ hμtr hμ' hμ'tr ?_ ?_
    · have h1 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [re_trace_nonneg hσ]
    · rw [← e]
      exact hμpos.smul he.le
    · rw [← e]
      exact hμ'pos.smul he.le
  have hF0 := fidelity_nonneg (posSemidef_rhoPow n) hσ
  have hF2 : fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) := by
    by_contra hcon
    push Not at hcon
    have hE := Real.exp_pos (-(n : ℝ) / 2000000)
    have hFpos : 0 < fidelity (rhoPow n) σ ^ 2 := hE.trans hcon
    set η := (fidelity (rhoPow n) σ ^ 2 - Real.exp (-(n : ℝ) / 2000000)) /
      (2 * fidelity (rhoPow n) σ ^ 2) with hη
    have hη0 : 0 < η := div_pos (sub_pos.mpr hcon) (by positivity)
    have h1 := key η hη0
    have h2 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have h3 := le_trans (mul_le_mul_of_nonneg_right h2 hFpos.le) h1
    have hηF : η * fidelity (rhoPow n) σ ^ 2 =
        (fidelity (rhoPow n) σ ^ 2 - Real.exp (-(n : ℝ) / 2000000)) / 2 := by
      rw [hη, div_mul_eq_mul_div, mul_div_mul_right _ _ hFpos.ne']
    have e : (1 - η) * fidelity (rhoPow n) σ ^ 2 =
        fidelity (rhoPow n) σ ^ 2 - η * fidelity (rhoPow n) σ ^ 2 := by ring
    linarith
  rw [← exp_quarter_sq] at hF2
  exact (pow_le_pow_iff_left₀ hF0 (Real.exp_pos _).le two_ne_zero).mp hF2

theorem cor_cond_rate_mono (r : ℝ) (hr : conditionalRate ≤ r) (n : ℕ)
    (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) (τ τ' : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) (hτ : τ.PosSemidef) (hτtr : τ.trace.re ≤ 1)
    (hτ' : τ'.PosSemidef) (hτ'tr : τ'.trace.re ≤ 1)
    (hAB : (Real.exp (-(n * r)) • tensorOne τ - marginal cutAB σ).PosSemidef)
    (hAC : (Real.exp (-(n * r)) • tensorOne τ' - marginal cutAC σ).PosSemidef) :
    (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).im = 0 ∧
      0 ≤ (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ∧
      (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤ Real.exp (-(n : ℝ) / 2000000) := by
  have hc : 0 ≤ Real.exp (-(n * conditionalRate)) - Real.exp (-(n * r)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n))))
  have key : ∀ (μ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
      (M : Matrix (Fin n → Pair) (Fin n → Pair) ℂ), μ.PosSemidef →
      (Real.exp (-(n * r)) • tensorOne μ - M).PosSemidef →
      (Real.exp (-(n * conditionalRate)) • tensorOne μ - M).PosSemidef := by
    intro μ M hμ h
    have hμ1 : (tensorOne μ).PosSemidef := by
      rw [tensorOne_eq]
      exact (posSemidef_submatrix_equiv _).mpr (posSemidef_kronecker_one hμ)
    have h2 := (hμ1.smul hc).add h
    convert h2 using 1
    rw [sub_smul]
    abel
  exact B0048.no_conditional_smoothing n σ τ τ' hσ htr hτ hτtr hτ' hτ'tr (key τ _ hτ hAB)
    (key τ' _ hτ' hAC)

theorem ball_feasible_sub {E X : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
    {ρ : Matrix (E × X) (E × X) ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace.re = 1)
    (normalized : Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, ∃ M : Matrix (E × X) (E × X) ℂ, ∃ μ : Matrix E E ℂ,
      smoothMinEntropy normalized ε ρ = r ∧ M.PosSemidef ∧ M.trace.re ≤ 1 ∧
        purifiedDistance ρ M ≤ ε ∧ μ.PosSemidef ∧ μ.trace.re ≤ 1 ∧
          (Real.exp (-(r - η)) • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).PosSemidef := by
  have hlo := (neg_log_card_le_condMinEntropy hρ h1).trans
    (condMinEntropy_le_smoothMinEntropy hρ h1 normalized hε0)
  have hhi := smoothMinEntropy_le hρ h1 normalized hε0 hε1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, smoothMinEntropy normalized ε ρ = r :=
    ⟨_, (EReal.coe_toReal (lt_of_le_of_lt hhi (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le hlo).ne').symm⟩
  have hlt : ((r - η / 2 : ℝ) : EReal) < smoothMinEntropy normalized ε ρ := by
    rw [hr]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [smoothMinEntropy, lt_sSup_iff] at hlt
  obtain ⟨_, ⟨M, ⟨hM, htr, hP⟩, rfl⟩, hlt'⟩ := hlt
  obtain ⟨μ, hμ, hμtr, hpos⟩ := mem_minEntropyFeasible_of_le
    (mem_minEntropyFeasible_of_le_condMinEntropy hlt'.le (half_pos hη))
    (by linarith : r - η ≤ r - η / 2 - η / 2)
  refine ⟨r, M, μ, hr, hM, ?_, hP, hμ, hμtr, hpos⟩
  cases normalized
  · exact htr
  · exact le_of_eq htr

theorem cor_chain_targets (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (dE k : ℕ)
    (S : Fin k → Finset κ) (normalized : Bool) (ε η : ℝ)
    (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ) (hS : Antitone S) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hη : 0 < η) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re = 1)
    (hslack : chainSlack ε k < 1) :
    ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
      purifiedDistance ρ σ ≤ Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) ∧
      ∀ j, smoothMinEntropy normalized ε (marginalOn (S j) ρ) -
          ((η + Real.log k - 2 * Real.log (1 - chainSlack ε k) : ℝ) : EReal) ≤
        condMinEntropy (marginalOn (S j) σ) := by
  have hmarg : ∀ T : Finset κ, (marginalOn T ρ).PosSemidef ∧ (marginalOn T ρ).trace.re = 1 :=
    fun T => ⟨posSemidef_marginalOn T hρ, by rw [trace_marginalOn]; exact hρ1⟩
  choose r M μ hr hMμ using fun j => ball_feasible_sub (hmarg (S j)).1 (hmarg (S j)).2
    normalized hε0 hε1 hη
  obtain ⟨σ, hσ, hσ1, hP, hH⟩ := B0085.R0190 κ d dE k S ε ρ M μ (fun j => r j - η) hS hε0 hρ
    hρ1 (fun j => ⟨(hMμ j).1, (hMμ j).2.1, (hMμ j).2.2.1⟩)
    (fun j => ⟨(hMμ j).2.2.2.1, (hMμ j).2.2.2.2.1, (hMμ j).2.2.2.2.2⟩) hslack
  refine ⟨σ, hσ, hσ1, hP, fun j => ?_⟩
  have hHj : ((r j - η - Real.log k + 2 * Real.log (1 - chainSlack ε k) : ℝ) : EReal) ≤
      condMinEntropy (marginalOn (S j) σ) := hH j
  rw [hr]
  refine le_trans ?_ hHj
  rw [← EReal.coe_sub]
  refine EReal.coe_le_coe_iff.mpr ?_
  linarith

theorem exists_product_state {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {dE : ℕ}
    {ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace.re = 1) :
    ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
      ∀ T : Finset κ, ((Real.log (Fintype.card (IdxIn d T)) : ℝ) : EReal) ≤
        condMinEntropy (marginalOn T σ) := by
  set N := Fintype.card (Idx d) with hN
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · have : IsEmpty (Idx d) := Fintype.card_eq_zero_iff.mp h
      simp [Matrix.trace] at hρ1
    · exact h
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  set ω := conditioningMarginal ρ with hω
  have hωpsd : ω.PosSemidef := posSemidef_conditioningMarginal hρ
  have hω1 : ω.trace.re = 1 := by rw [hω, trace_conditioningMarginal]; exact hρ1
  set σ := ((N : ℝ)⁻¹) • (ω ⊗ₖ (1 : Matrix (Idx d) (Idx d) ℂ)) with hσ
  have hσpsd : σ.PosSemidef :=
    (posSemidef_kronecker_one hωpsd).smul (inv_nonneg.mpr hNr.le)
  refine ⟨σ, hσpsd, ?_, fun T => ?_⟩
  · rw [hσ, trace_smul, trace_kronecker, trace_one, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, hω1, one_mul,
      ← hN, inv_mul_cancel₀ hNr.ne']
  · have hprod : 0 < Fintype.card (IdxIn d T) * Fintype.card (IdxOut d T) := by
      rw [← card_idx_eq]
      exact hNpos
    obtain ⟨hin, hout⟩ := mul_ne_zero_iff.mp hprod.ne'
    have hinr : (0 : ℝ) < Fintype.card (IdxIn d T) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hin)
    have hcard : (Fintype.card (IdxOut d T) : ℝ) * (N : ℝ)⁻¹ =
        (Fintype.card (IdxIn d T) : ℝ)⁻¹ := by
      rw [hN, card_idx_eq (d := d) T]
      push_cast
      have hout' : (Fintype.card (IdxOut d T) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hout
      field_simp
    apply le_condMinEntropy
    refine ⟨ω, hωpsd, hω1.le, ?_⟩
    rw [hσ, marginalOn_smul, marginalOn_kronecker_one, ← Complex.ofReal_natCast,
      ofReal_smul_eq, smul_smul, mul_comm ((N : ℝ)⁻¹), hcard, Real.exp_neg, Real.exp_log hinr,
      sub_self]
    exact PosSemidef.zero

theorem cor_chain_constant (κ : Type) [Fintype κ] [DecidableEq κ] (k : ℕ) (hk : 0 < k)
    (S : Fin k → Finset κ) (hS : Antitone S) :
    Tendsto (fun ε => if chainSlack ε k ≤ 1 / 8 then
        Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) else 1) (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (d : κ → ℕ) (dE : ℕ)
      (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
      ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
        purifiedDistance ρ σ ≤ (if chainSlack ε k ≤ 1 / 8 then
          Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) else 1) ∧
        ∀ j, smoothMinEntropy true ε (marginalOn (S j) ρ) -
            ((Real.log (2 * k) : ℝ) : EReal) ≤ condMinEntropy (marginalOn (S j) σ) := by
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun ε => chainSlack ε k) (𝓝 0) (𝓝 0) := by
      have h := (continuous_chainSlack k).tendsto 0
      rwa [chainSlack_zero] at h
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), chainSlack ε k ≤ 1 / 8 :=
      hlim.eventually (Iic_mem_nhds (by norm_num))
    have hf : Tendsto (fun ε => Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2)) (𝓝 0)
        (𝓝 0) := by
      have hc : Continuous fun ε => Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) :=
        Real.continuous_sqrt.comp ((continuous_const.mul (continuous_chainSlack k)).sub
          ((continuous_chainSlack k).pow 2))
      have h := hc.tendsto 0
      simpa [chainSlack_zero] using h
    refine (hf.congr' ?_).mono_left nhdsWithin_le_nhds
    filter_upwards [hev] with ε hε
    exact (ite_eq_left hε).symm
  · intro ε hε0 hε1 d dE ρ hρ hρ1
    have hkr : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hlog2k : Real.log (2 * k) = Real.log 2 + Real.log k :=
      Real.log_mul (by norm_num) (by positivity)
    have hlogk : 0 ≤ Real.log k := Real.log_nonneg hkr
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hsmall : chainSlack ε k ≤ 1 / 8
    · have hpos : 0 < 1 - chainSlack ε k := by linarith
      obtain ⟨σ, hσ, hσ1, hP, hH⟩ := cor_chain_targets κ d dE k S true ε (Real.log (3 / 2)) ρ
        hS hε0.le hε1 (Real.log_pos (by norm_num)) hρ hρ1 (by linarith)
      refine ⟨σ, hσ, hσ1, ?_, fun j => le_trans ?_ (hH j)⟩
      · rw [ite_eq_left hsmall]
        exact hP
      · refine EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr ?_)
        have h1 : Real.log (2 * ((1 - chainSlack ε k) * (1 - chainSlack ε k))) =
            Real.log 2 + (Real.log (1 - chainSlack ε k) + Real.log (1 - chainSlack ε k)) := by
          rw [Real.log_mul (by norm_num) (mul_pos hpos hpos).ne',
            Real.log_mul hpos.ne' hpos.ne']
        have h2 : Real.log (3 / 2) ≤
            Real.log (2 * ((1 - chainSlack ε k) * (1 - chainSlack ε k))) :=
          Real.log_le_log (by norm_num) (by
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - chainSlack ε k - 7 / 8)
              (by linarith : (0 : ℝ) ≤ 1 - chainSlack ε k + 7 / 8)])
        linarith
    · obtain ⟨σ, hσ, hσ1, hH⟩ := exists_product_state (d := d) hρ hρ1
      refine ⟨σ, hσ, hσ1, ?_, fun j => ?_⟩
      · rw [ite_eq_right hsmall]
        exact purifiedDistance_le_one hρ hσ
      · have hS1 : smoothMinEntropy true ε (marginalOn (S j) ρ) ≤
            ((Real.log (Fintype.card (IdxIn d (S j))) : ℝ) : EReal) := by
          refine sSup_le ?_
          rintro _ ⟨M', ⟨-, htr', -⟩, rfl⟩
          have h := condMinEntropy_le_of_trace (M := M') one_pos
            (by simpa using htr' : M'.trace.re = 1).ge
          rwa [div_one] at h
        refine le_trans (EReal.sub_le_sub hS1 le_rfl) (le_trans ?_ (hH (S j)))
        rw [← EReal.coe_sub]
        exact EReal.coe_le_coe_iff.mpr (by linarith)

theorem isChain_nonempty_iff (κ : Type) [Fintype κ] [DecidableEq κ] :
    IsChain (· ⊆ ·) (((Finset.univ : Finset κ).powerset.erase ∅ : Finset (Finset κ)) :
      Set (Finset κ)) ↔ Fintype.card κ ≤ 1 := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (not_le.mp hlt)
    have hmem : ∀ x : κ, ({x} : Finset κ) ∈
        (((Finset.univ : Finset κ).powerset.erase ∅ : Finset (Finset κ)) : Set (Finset κ)) :=
      fun x => Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty x,
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩)
    rcases h (hmem a) (hmem b) (fun e => hab (Finset.singleton_inj.mp e)) with h1 | h1
    · exact hab (Finset.singleton_subset_singleton.mp h1)
    · exact hab (Finset.singleton_subset_singleton.mp h1).symm
  · intro h S _ T hT _
    have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp h
    left
    obtain ⟨y, hy⟩ :=
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp hT)).1
    intro x _
    rwa [@Subsingleton.elim κ hsub x y]

theorem cor_chain_all (κ : Type) [Fintype κ] [DecidableEq κ] (normalized : Bool) :
    (SimultaneousSmoothing κ ((Finset.univ : Finset κ).powerset.erase ∅) normalized ↔
      Fintype.card κ ≤ 1) ∧
    (WeakSimultaneousSmoothing κ ((Finset.univ : Finset κ).powerset.erase ∅) normalized ↔
      Fintype.card κ ≤ 1) := by
  have h := B0085.R0191 κ ((Finset.univ : Finset κ).powerset.erase ∅) normalized
  exact ⟨h.1.symm.trans (isChain_nonempty_iff κ), h.2.symm.trans (isChain_nonempty_iff κ)⟩

end P0009Chain
