module

public import B0098
public import P0009Marginal.Clip

public section

namespace P0009Marginal

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem smoothMinEntropyTrace_attained {ω : Matrix ι ι ℂ} (hω : Subnormalised ω) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ τ : Matrix ι ι ℂ, Subnormalised τ ∧ traceDistance ω τ ≤ ε ∧
      lamMax τ = infLamMaxTraceBall ε ω ∧ smoothMinEntropyTrace ε ω = minEntropy τ := by
  obtain ⟨a, hadef⟩ : ∃ a, a = infLamMaxTraceBall ε ω := ⟨_, rfl⟩
  have ha : 0 ≤ a := hadef ▸ infLamMaxTraceBall_nonneg ε ω
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = hω.1.1.cfc (clip a) * ω * (hω.1.1.cfc (clip a))ᴴ := ⟨_, rfl⟩
  have hdiff : (ω - τ).PosSemidef := by
    rw [hτdef]
    exact sub_cfc_clip_mul_mul hω.1 ha
  have hloss : (ω - τ).trace.re = ∑ k, max (hω.1.1.eigenvalues k - a) 0 := by
    rw [hτdef]
    exact clip_trace_loss hω.1 ha
  have hL := sum_max_sub_infLamMaxTraceBall_le hω hε
  rw [← hadef] at hL
  have hτpsd : τ.PosSemidef := by
    rw [hτdef]
    exact hω.1.mul_mul_conjTranspose_same _
  have htr : τ.trace.re ≤ ω.trace.re := by
    have h := re_trace_nonneg hdiff
    rw [trace_sub, Complex.sub_re] at h
    linarith
  have hsub : Subnormalised τ := ⟨hτpsd, htr.trans hω.2⟩
  have hΔ : traceDistance ω τ = (ω - τ).trace.re := by
    rw [traceDistance, traceNorm_of_posSemidef hdiff, ← Complex.sub_re, ← trace_sub,
      abs_of_nonneg (re_trace_nonneg hdiff)]
    ring
  have hΔε : traceDistance ω τ ≤ ε := by
    rw [hΔ, hloss]
    exact hL
  have hlam_le : lamMax τ ≤ a := by
    rcases isEmpty_or_nonempty ι with _ | _
    · rw [lamMax_eq hτpsd.1, Real.iSup_of_isEmpty]
      exact ha
    · refine (lamMax_le_iff hτpsd.1 a).mpr ?_
      rw [hτdef]
      exact smul_one_sub_cfc_clip_mul_mul hω.1 ha
  have hlam_ge : a ≤ lamMax τ := by
    rw [hadef]
    exact csInf_le (bddBelow_lamMax_traceBall ε ω) ⟨τ, hsub, hΔε, rfl⟩
  have hlam : lamMax τ = a := le_antisymm hlam_le hlam_ge
  exact ⟨τ, hsub, hΔε, hlam.trans hadef,
    le_antisymm (smoothMinEntropyTrace_le_of_lamMax_le (hlam_le.trans hadef.le))
      (le_iSup₂_of_le τ ⟨hsub, hΔε⟩ le_rfl)⟩

theorem smoothMinEntropyTrace_eq {ω : Matrix ι ι ℂ} (hω : Subnormalised ω) {ε : ℝ}
    (hε : 0 ≤ ε) :
    smoothMinEntropyTrace ε ω = if infLamMaxTraceBall ε ω ≤ 0 then ⊤ else
      ((-Real.log (infLamMaxTraceBall ε ω) : ℝ) : EReal) := by
  obtain ⟨τ, -, -, hlam, he⟩ := smoothMinEntropyTrace_attained hω hε
  rw [he, minEntropy, hlam]

noncomputable def smoothMinEntropyTraceBase (b ε : ℝ) (ρ : Matrix ι ι ℂ) : EReal :=
  ⨆ (τ : Matrix ι ι ℂ) (_ : Subnormalised τ ∧ traceDistance ρ τ ≤ ε), minEntropyBase b τ

theorem base_independence_trace (ε b : ℝ) (ρ σ : Matrix ι ι ℂ) (hb : 1 < b) :
    smoothMinEntropyTraceBase b ε ρ ≤ minEntropyBase b σ ↔
      smoothMinEntropyTrace ε ρ ≤ minEntropy σ := by
  unfold smoothMinEntropyTraceBase smoothMinEntropyTrace
  rw [iSup₂_le_iff, iSup₂_le_iff]
  exact forall₂_congr fun τ _ => entropy_value_base_le_iff hb (lamMax τ) (lamMax σ)

end P0009Marginal
