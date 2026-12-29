module

public import P0009Chain.ChainSlack
public import P0009Chain.Attain

public section

namespace P0009Chain

open Matrix B0085 B0085.Statements Filter
open scoped ComplexOrder Kronecker Topology

theorem cor_chain_targets_exact_slack (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ)
    (dE k : ℕ) (S : Fin k → Finset κ) (normalized : Bool) (ε : ℝ)
    (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ) (hS : Antitone S) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re = 1) (hslack : chainSlack ε k < 1) :
    ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
      purifiedDistance ρ σ ≤ chainSlack ε k ∧
      ∀ j, smoothMinEntropy normalized ε (marginalOn (S j) ρ) -
          ((Real.log k - 2 * Real.log (1 - chainSlack ε k) : ℝ) : EReal) ≤
        condMinEntropy (marginalOn (S j) σ) := by
  have hmarg : ∀ T : Finset κ, (marginalOn T ρ).PosSemidef ∧ (marginalOn T ρ).trace.re = 1 :=
    fun T => ⟨posSemidef_marginalOn T hρ, by rw [trace_marginalOn]; exact hρ1⟩
  choose r M μ hr hM hμ hμtr hpos using fun j => exists_ball_attained (hmarg (S j)).1
    (hmarg (S j)).2 normalized hε0 hε1
  obtain ⟨σ, hσ, hσ1, hP, hH⟩ := chain_smoothing_slack κ d dE k S ε ρ M μ r hS hε0 hρ hρ1
    (fun j => ⟨(hM j).1, trace_le_of_smoothingBall (hM j), (hM j).2.2⟩)
    (fun j => ⟨hμ j, hμtr j, hpos j⟩) hslack
  refine ⟨σ, hσ, hσ1, hP, fun j => ?_⟩
  rw [hr j]
  refine le_trans ?_ (hH j)
  rw [← EReal.coe_sub]
  exact EReal.coe_le_coe_iff.mpr (le_of_eq (by ring))

theorem cor_chain_targets_exact (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (dE k : ℕ)
    (S : Fin k → Finset κ) (normalized : Bool) (ε : ℝ)
    (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ) (hS : Antitone S) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re = 1) (hslack : chainSlack ε k < 1) :
    ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
      purifiedDistance ρ σ ≤ Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) ∧
      ∀ j, smoothMinEntropy normalized ε (marginalOn (S j) ρ) -
          ((Real.log k - 2 * Real.log (1 - chainSlack ε k) : ℝ) : EReal) ≤
        condMinEntropy (marginalOn (S j) σ) := by
  obtain ⟨σ, hσ, hσ1, hP, hH⟩ :=
    cor_chain_targets_exact_slack κ d dE k S normalized ε ρ hS hε0 hε1 hρ hρ1 hslack
  exact ⟨σ, hσ, hσ1, hP.trans (slack_le_sqrt (chainSlack_nonneg hε0 k) hslack.le), hH⟩

theorem product_state_bounds {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {dE : ℕ}
    {ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace.re = 1) (ε : ℝ) :
    ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ,
      σ = ((Fintype.card (Idx d) : ℝ)⁻¹) •
        (conditioningMarginal ρ ⊗ₖ (1 : Matrix (Idx d) (Idx d) ℂ)) ∧
      σ.PosSemidef ∧ σ.trace.re = 1 ∧ purifiedDistance ρ σ ≤ 1 ∧
      ∀ T : Finset κ, smoothMinEntropy true ε (marginalOn T ρ) ≤
          ((Real.log (Fintype.card (IdxIn d T)) : ℝ) : EReal) ∧
        ((Real.log (Fintype.card (IdxIn d T)) : ℝ) : EReal) ≤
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
  refine ⟨σ, rfl, hσpsd, ?_, purifiedDistance_le_one hρ hσpsd, fun T => ⟨?_, ?_⟩⟩
  · rw [hσ, trace_smul, trace_kronecker, trace_one, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, hω1, one_mul,
      ← hN, inv_mul_cancel₀ hNr.ne']
  · refine sSup_le ?_
    rintro _ ⟨M', ⟨-, htr', -⟩, rfl⟩
    have h := condMinEntropy_le_of_trace (M := M') one_pos
      (by simpa using htr' : M'.trace.re = 1).ge
    rwa [div_one] at h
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

theorem cor_product_state {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {dE : ℕ}
    {ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace.re = 1) (ε : ℝ) :
    ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ,
      σ = ((Fintype.card (Idx d) : ℝ)⁻¹) •
        (conditioningMarginal ρ ⊗ₖ (1 : Matrix (Idx d) (Idx d) ℂ)) ∧
      σ.PosSemidef ∧ σ.trace.re = 1 ∧ purifiedDistance ρ σ ≤ 1 ∧
      ∀ T : Finset κ, smoothMinEntropy true ε (marginalOn T ρ) ≤
        condMinEntropy (marginalOn T σ) := by
  obtain ⟨σ, hσ, hpsd, htr, hP, hH⟩ := product_state_bounds (d := d) hρ hρ1 ε
  exact ⟨σ, hσ, hpsd, htr, hP, fun T => (hH T).1.trans (hH T).2⟩

theorem sharp_cutoff_pos : 0 < 1 - 1 / Real.sqrt 2 := by
  have h : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h2 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr h
  linarith

theorem eighth_le_sharp_cutoff : (1 : ℝ) / 8 ≤ 1 - 1 / Real.sqrt 2 := by
  have hs : 8 / 7 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h : 1 / Real.sqrt 2 ≤ 7 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem neg_log_two_le_of_sharp {e : ℝ} (h : e ≤ 1 - 1 / Real.sqrt 2) :
    -Real.log 2 ≤ 2 * Real.log (1 - e) := by
  have h0 : 0 < 1 / Real.sqrt 2 := by positivity
  have h1 : 1 / Real.sqrt 2 ≤ 1 - e := by linarith
  have h2 : (1 / Real.sqrt 2) ^ 2 ≤ (1 - e) ^ 2 := pow_le_pow_left₀ h0.le h1 2
  have h3 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have h4 : Real.log (1 / 2) ≤ Real.log ((1 - e) ^ 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_pow, one_div, Real.log_inv] at h4
  push_cast at h4
  linarith

theorem tendsto_slack_ite (k : ℕ) {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) :
    Tendsto (fun ε => if chainSlack ε k ≤ c then f (chainSlack ε k) else 1) (𝓝[>] 0)
      (𝓝 0) := by
  have hlim : Tendsto (fun ε => chainSlack ε k) (𝓝 0) (𝓝 0) := by
    have h := (continuous_chainSlack k).tendsto 0
    rwa [chainSlack_zero] at h
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), chainSlack ε k ≤ c := hlim.eventually (Iic_mem_nhds hc)
  have h2 : Tendsto (fun ε => f (chainSlack ε k)) (𝓝 0) (𝓝 0) := by
    have h := (hf.tendsto 0).comp hlim
    rwa [hf0] at h
  refine (h2.congr' ?_).mono_left nhdsWithin_le_nhds
  filter_upwards [hev] with ε hε
  exact (ite_eq_left hε).symm

theorem cor_chain_constant_sharp_slack (κ : Type) [Fintype κ] [DecidableEq κ] (k : ℕ)
    (hk : 0 < k) (S : Fin k → Finset κ) (hS : Antitone S) :
    Tendsto (fun ε => if chainSlack ε k ≤ 1 - 1 / Real.sqrt 2 then chainSlack ε k else 1)
      (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (d : κ → ℕ) (dE : ℕ)
      (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
      ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
        purifiedDistance ρ σ ≤
          (if chainSlack ε k ≤ 1 - 1 / Real.sqrt 2 then chainSlack ε k else 1) ∧
        ∀ j, smoothMinEntropy true ε (marginalOn (S j) ρ) -
            ((Real.log (2 * k) : ℝ) : EReal) ≤ condMinEntropy (marginalOn (S j) σ) := by
  refine ⟨tendsto_slack_ite k sharp_cutoff_pos (f := fun e => e) continuous_id rfl, ?_⟩
  intro ε hε0 hε1 d dE ρ hρ hρ1
  have hkr : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hlog2k : Real.log (2 * k) = Real.log 2 + Real.log k :=
    Real.log_mul (by norm_num) (by positivity)
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hkr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hsmall : chainSlack ε k ≤ 1 - 1 / Real.sqrt 2
  · have hlt : chainSlack ε k < 1 := by
      have : 0 < 1 / Real.sqrt 2 := by positivity
      linarith
    obtain ⟨σ, hσ, hσ1, hP, hH⟩ :=
      cor_chain_targets_exact_slack κ d dE k S true ε ρ hS hε0.le hε1 hρ hρ1 hlt
    refine ⟨σ, hσ, hσ1, ?_, fun j => le_trans ?_ (hH j)⟩
    · rw [ite_eq_left hsmall]
      exact hP
    · refine EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr ?_)
      have := neg_log_two_le_of_sharp hsmall
      linarith
  · obtain ⟨σ, -, hσ, hσ1, hP, hH⟩ := product_state_bounds (d := d) hρ hρ1 ε
    refine ⟨σ, hσ, hσ1, ?_, fun j => ?_⟩
    · rw [ite_eq_right hsmall]
      exact hP
    · refine le_trans (EReal.sub_le_sub (hH (S j)).1 le_rfl) (le_trans ?_ (hH (S j)).2)
      rw [← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (by linarith)

theorem cor_chain_constant_sharp (κ : Type) [Fintype κ] [DecidableEq κ] (k : ℕ) (hk : 0 < k)
    (S : Fin k → Finset κ) (hS : Antitone S) :
    Tendsto (fun ε => if chainSlack ε k ≤ 1 - 1 / Real.sqrt 2 then
        Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) else 1) (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (d : κ → ℕ) (dE : ℕ)
      (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
      ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
        purifiedDistance ρ σ ≤ (if chainSlack ε k ≤ 1 - 1 / Real.sqrt 2 then
          Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) else 1) ∧
        ∀ j, smoothMinEntropy true ε (marginalOn (S j) ρ) -
            ((Real.log (2 * k) : ℝ) : EReal) ≤ condMinEntropy (marginalOn (S j) σ) := by
  have hf : Continuous fun e : ℝ => Real.sqrt (2 * e - e ^ 2) :=
    Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).sub (continuous_id.pow 2))
  refine ⟨tendsto_slack_ite k sharp_cutoff_pos
    (f := fun e : ℝ => Real.sqrt (2 * e - e ^ 2)) hf (by simp), ?_⟩
  intro ε hε0 hε1 d dE ρ hρ hρ1
  obtain ⟨σ, hσ, hσ1, hP, hH⟩ :=
    (cor_chain_constant_sharp_slack κ k hk S hS).2 ε hε0 hε1 d dE ρ hρ hρ1
  refine ⟨σ, hσ, hσ1, ?_, hH⟩
  have hc1 : 1 - 1 / Real.sqrt 2 ≤ 1 := by
    have : 0 ≤ 1 / Real.sqrt 2 := by positivity
    linarith
  split_ifs at hP ⊢ with h
  · exact hP.trans (slack_le_sqrt (chainSlack_nonneg hε0.le k) (h.trans hc1))
  · exact hP

theorem cor_chain_constant_slack (κ : Type) [Fintype κ] [DecidableEq κ] (k : ℕ) (hk : 0 < k)
    (S : Fin k → Finset κ) (hS : Antitone S) :
    Tendsto (fun ε => if chainSlack ε k ≤ 1 / 8 then chainSlack ε k else 1) (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (d : κ → ℕ) (dE : ℕ)
      (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
      ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
        purifiedDistance ρ σ ≤ (if chainSlack ε k ≤ 1 / 8 then chainSlack ε k else 1) ∧
        ∀ j, smoothMinEntropy true ε (marginalOn (S j) ρ) -
            ((Real.log (2 * k) : ℝ) : EReal) ≤ condMinEntropy (marginalOn (S j) σ) := by
  refine ⟨tendsto_slack_ite k (by norm_num) (f := fun e => e) continuous_id rfl, ?_⟩
  intro ε hε0 hε1 d dE ρ hρ hρ1
  obtain ⟨σ, hσ, hσ1, hP, hH⟩ :=
    (cor_chain_constant_sharp_slack κ k hk S hS).2 ε hε0 hε1 d dE ρ hρ hρ1
  refine ⟨σ, hσ, hσ1, hP.trans ?_, hH⟩
  have hc8 := eighth_le_sharp_cutoff
  have hc1 : 1 - 1 / Real.sqrt 2 ≤ 1 := by
    have : 0 ≤ 1 / Real.sqrt 2 := by positivity
    linarith
  split_ifs with h1 h2 h2 <;> linarith

end P0009Chain
