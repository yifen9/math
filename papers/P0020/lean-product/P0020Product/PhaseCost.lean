module

public import P0020Product.Costs
public import P0020Product.Phase.Local

@[expose] public section

namespace P0020Product

open B0076 B0076.Statements
open B0059.Statements (Op IsLOStar IsLOCCChannel Target controlledPhase)
open scoped ENNReal Matrix

noncomputable def controlledPhaseChannel : Op (Fin 4 × Target) :=
  fun X => controlledPhase * X * controlledPhaseᴴ

theorem le_cost_of_forall {ι κ : Type} {S : Map ι κ → Prop} {N : Map ι κ} {x : ℝ}
    (h : ∀ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Map ι κ), (∀ t, S (G t)) →
      (∀ X, N X = ∑ t, (c t : ℂ) • G t X) → x ≤ ∑ t, |c t|) :
    ENNReal.ofReal x ≤ cost S N := by
  unfold cost
  refine le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun hG => ?_
  exact ENNReal.ofReal_le_ofReal (h m c G hG.1 hG.2)

theorem cor_controlled_phase_signed :
    ENNReal.ofReal (7 + 1 / 65536) ≤ cost IsSignedLO controlledPhaseChannel ∧
      cost IsLOCCChannel controlledPhaseChannel = 7 ∧
      cost IsLOCCChannel controlledPhaseChannel < cost IsSignedLO controlledPhaseChannel := by
  obtain ⟨m, c, Λ, hΛ, hdec, hsum⟩ := B0059.phase_upper
  have hup : cost IsLOCCChannel controlledPhaseChannel ≤ 7 := by
    have h := cost_le_of_hasDecomposition (S := IsLOCCChannel) (N := controlledPhaseChannel)
      ⟨m, c, Λ, hΛ, hdec, le_of_eq hsum⟩
    rwa [ENNReal.ofReal_ofNat] at h
  have hsep : (7 : ℝ≥0∞) ≤ cost IsLOCCChannel controlledPhaseChannel := by
    have h : ENNReal.ofReal 7 ≤ cost IsLOCCChannel controlledPhaseChannel :=
      le_cost_of_forall fun m c G hG hdec => B0059.phase_lower_sepStar m c G
        (fun t => B0059.IsLOCCChannel.isSEPStar (hG t)) hdec
    rwa [ENNReal.ofReal_ofNat] at h
  have hlo : ENNReal.ofReal (7 + 1 / 65536) ≤ cost IsLOStar controlledPhaseChannel :=
    le_cost_of_forall fun m c G hG hdec => B0059.phase_lower_loStar m c G hG hdec
  have hsl : cost IsLOStar controlledPhaseChannel ≤ cost IsSignedLO controlledPhaseChannel :=
    cost_mono (fun _ hG => isLOStar_of_isSignedLO hG) controlledPhaseChannel
  have h7 : ENNReal.ofReal 7 < ENNReal.ofReal (7 + 1 / 65536) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at h7
  have hL : cost IsLOCCChannel controlledPhaseChannel = 7 := le_antisymm hup hsep
  refine ⟨hlo.trans hsl, hL, ?_⟩
  rw [hL]
  exact h7.trans_le (hlo.trans hsl)

end P0020Product
