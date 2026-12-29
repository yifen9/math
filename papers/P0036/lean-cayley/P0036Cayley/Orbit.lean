module

public import P0036Cayley.Cayley

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped NNReal

theorem weightedDist_translation_mul_le {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] {s : ℕ}
    (φ : FreeGroup (Fin (s + 1)) →* Q) (hG : (translationNetwork φ).underlyingGraph.Connected)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (y u v : Q) :
    weightedDist (translationNetwork φ).underlyingGraph (fun _ _ => ℓ) (y * u) (y * v) ≤
      weightedDist (translationNetwork φ).underlyingGraph (fun _ _ => ℓ) u v := by
  let G := (translationNetwork φ).underlyingGraph
  let L : G →g G := ⟨(fun a : Q => y * a : Q → Q), fun hab =>
    cayleyNetwork_adj_mul (fun i => φ (FreeGroup.of i.succ)) (φ (FreeGroup.of 0)) y hab⟩
  have hw : IsEdgeWeight G (fun _ _ => ℓ) := fun _ _ _ => ⟨hℓ, rfl⟩
  have : Nonempty (G.Walk u v) := hG.preconnected u v
  show weightedDist G (fun _ _ => ℓ) (y * u) (y * v) ≤
    ⨅ q : G.Walk u v, dartWalkLength (fun _ _ => ℓ) q
  refine le_ciInf fun q => ?_
  calc weightedDist G (fun _ _ => ℓ) (y * u) (y * v) ≤ dartWalkLength (fun _ _ => ℓ) (q.map L) :=
        weightedDist_le hw (q.map L)
    _ = dartWalkLength (fun _ _ => ℓ) q := by
        have hlen : (q.map L).length = q.length := SimpleGraph.Walk.length_map L q
        rw [dartWalkLength_const ℓ (q.map L), dartWalkLength_const ℓ q, hlen]

theorem weightedDist_translation_mul {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] {s : ℕ}
    (φ : FreeGroup (Fin (s + 1)) →* Q) (hG : (translationNetwork φ).underlyingGraph.Connected)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (y u v : Q) :
    weightedDist (translationNetwork φ).underlyingGraph (fun _ _ => ℓ) (y * u) (y * v) =
      weightedDist (translationNetwork φ).underlyingGraph (fun _ _ => ℓ) u v := by
  refine le_antisymm (weightedDist_translation_mul_le φ hG hℓ y u v) ?_
  have h := weightedDist_translation_mul_le φ hG hℓ y⁻¹ (y * u) (y * v)
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h

end P0036Cayley
