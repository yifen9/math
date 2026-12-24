module

public import P0020.Theorems
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace P0020

open Matrix B0059.Statements
open scoped Kronecker ENNReal

noncomputable def cost {ι κ : Type} (S : (Matrix ι ι ℂ → Matrix κ κ ℂ) → Prop)
    (N : Matrix ι ι ℂ → Matrix κ κ ℂ) : ℝ≥0∞ :=
  ⨅ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Matrix ι ι ℂ → Matrix κ κ ℂ)
    (_ : (∀ t, S (G t)) ∧ ∀ X, N X = ∑ t, (c t : ℂ) • G t X), ENNReal.ofReal (∑ t, |c t|)

def zeroSwapChannel (d k : ℕ) : Op (TensorIndex d k × TensorIndex d k) :=
  fun X => zeroSwapPower d k * X * (zeroSwapPower d k)ᴴ

def controlledPhaseChannel : Op (Fin 4 × Target) :=
  fun X => controlledPhase * X * controlledPhaseᴴ

section General

variable {ι κ : Type} {S T : (Matrix ι ι ℂ → Matrix κ κ ℂ) → Prop}
  {N : Matrix ι ι ℂ → Matrix κ κ ℂ}

theorem cost_le (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Matrix ι ι ℂ → Matrix κ κ ℂ)
    (hG : ∀ t, S (G t)) (hN : ∀ X, N X = ∑ t, (c t : ℂ) • G t X) :
    cost S N ≤ ENNReal.ofReal (∑ t, |c t|) := by
  unfold cost
  exact iInf_le_of_le m (iInf_le_of_le c (iInf_le_of_le G (iInf_le_of_le ⟨hG, hN⟩ le_rfl)))

theorem le_cost {v : ℝ}
    (h : ∀ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Matrix ι ι ℂ → Matrix κ κ ℂ),
      (∀ t, S (G t)) → (∀ X, N X = ∑ t, (c t : ℂ) • G t X) → v ≤ ∑ t, |c t|) :
    ENNReal.ofReal v ≤ cost S N := by
  unfold cost
  exact le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun hG =>
    ENNReal.ofReal_le_ofReal (h m c G hG.1 hG.2)

theorem cost_mono (h : ∀ G, S G → T G) : cost T N ≤ cost S N := by
  unfold cost
  exact le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun hG =>
    iInf_le_of_le m (iInf_le_of_le c (iInf_le_of_le G
      (iInf_le_of_le ⟨fun t => h _ (hG.1 t), hG.2⟩ le_rfl)))

end General

end P0020
