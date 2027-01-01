module

public import P0069.Theorems

public section

namespace P0069

open B0189 B0189.Statements Filter Topology
open scoped InnerProductSpace ComplexOrder

theorem petzRenyiRadius_nonneg (a : ℝ) (G : Graph) : 0 ≤ petzRenyiRadius a G := by
  rw [petzRenyiRadius_eq]
  exact le_csInf (radiusValues_nonempty a G) fun _ hx => hx.1

theorem petzRenyiRadius_le_limit {a : ℝ} (ha : 1 < a) (G : Graph) :
    petzRenyiRadius a G ≤ complementApproximateProjectiveRank G :=
  ge_of_tendsto (thm_radiusLimits.2.1.2.1 G)
    ((eventually_ge_atTop a).mono fun _ hb => thm_radiusLimits.2.1.1 a _ ha hb G)

theorem isLUB_petzRenyiRadius (G : Graph) {s : Set ℝ} (hs : s ⊆ Set.Ioi 1)
    (he : ∀ᶠ b in atTop, b ∈ s) :
    IsLUB ((fun a => petzRenyiRadius a G) '' s) (complementApproximateProjectiveRank G) := by
  refine ⟨?_, fun u hu => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact petzRenyiRadius_le_limit (hs ha) G
  · exact le_of_tendsto (thm_radiusLimits.2.1.2.1 G) (he.mono fun b hb => hu ⟨b, hb, rfl⟩)

theorem cor_supremum (G : Graph) :
    complementApproximateProjectiveRank G = sSup ((fun a => petzRenyiRadius a G) '' Set.Ici 2) ∧
    complementApproximateProjectiveRank G = sSup ((fun a => petzRenyiRadius a G) '' Set.Ioi 1) ∧
    ∀ a : ℝ, 1 < a → petzRenyiRadius a G ≤ complementProjectiveRank G := by
  refine ⟨?_, ?_, fun a ha => (petzRenyiRadius_le_limit ha G).trans
    (thm_radiusLimits.2.2.1.2.2 G)⟩
  · refine ((isLUB_petzRenyiRadius G ?_ (eventually_ge_atTop 2)).csSup_eq
      (Set.nonempty_Ici.image _)).symm
    intro b hb
    exact lt_of_lt_of_le one_lt_two hb
  · exact ((isLUB_petzRenyiRadius G Set.Subset.rfl (eventually_gt_atTop 1)).csSup_eq
      (Set.nonempty_Ioi.image _)).symm

theorem continuousAt_powerMean {ι : Type} [Fintype ι] (w x : ι → ℝ) {a : ℝ} (ha : 1 < a) :
    ContinuousAt (fun b : ℝ => (∑ k, w k * x k ^ (b - 1)) ^ (b - 1)⁻¹) a := by
  have h1 : 0 < a - 1 := sub_pos.mpr ha
  have hg : ContinuousAt (fun b : ℝ => b - 1) a := continuousAt_id.sub continuousAt_const
  refine ContinuousAt.rpow ?_ (hg.inv₀ h1.ne') (Or.inr (inv_pos.mpr h1))
  exact tendsto_finsetSum _ fun k _ =>
    continuousAt_const.mul (continuousAt_const.rpow hg (Or.inr h1))

theorem continuousAt_expPetzRenyiDivergence {d : ℕ} {T S : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.PosSemidef) (hS : S.PosDef) {a : ℝ} (ha : 1 < a) :
    ContinuousAt (fun b : ℝ => expPetzRenyiDivergence b T S) a := by
  refine (continuousAt_powerMean
    (fun k : Fin d × Fin d => hT.1.eigenvalues k.1 *
      ‖⟪hS.1.eigenvectorBasis k.2, hT.1.eigenvectorBasis k.1⟫_ℂ‖ ^ 2)
    (fun k => hT.1.eigenvalues k.1 / hS.1.eigenvalues k.2) ha).congr ?_
  filter_upwards [lt_mem_nhds ha] with b hb
  exact (expPetzRenyiDivergence_eq hT hS hb).symm

theorem cor_rightContinuous (G : Graph) {a : ℝ} (ha : 1 < a) :
    ContinuousWithinAt (fun b : ℝ => petzRenyiRadius b G) (Set.Ici a) a := by
  show Tendsto (fun b : ℝ => petzRenyiRadius b G) (𝓝[Set.Ici a] a) (𝓝 (petzRenyiRadius a G))
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact hc.trans_le (petzRenyiRadius_mono ha hb G)
  · obtain ⟨c', hc1, hc2⟩ := exists_between hc
    have hc0 : 0 ≤ c' := (petzRenyiRadius_nonneg a G).trans hc1.le
    have hc1' : sInf (radiusValues a G) < c' := hc1
    obtain ⟨x, ⟨-, d, S, T, hS, hStr, hT, hTo, hD⟩, hx⟩ :=
      exists_lt_of_csInf_lt (radiusValues_nonempty a G) hc1'
    have hev : ∀ᶠ b in 𝓝 a, ∀ v, expPetzRenyiDivergence b (T v) S < c' :=
      eventually_all.2 fun v => Tendsto.eventually
        (continuousAt_expPetzRenyiDivergence (hT v).1 hS ha) (gt_mem_nhds ((hD v).trans_lt hx))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev] with b hb
    refine lt_of_le_of_lt ?_ hc2
    rw [petzRenyiRadius_eq]
    exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc0, d, S, T, hS, hStr, hT, hTo, fun v => (hb v).le⟩

end P0069
