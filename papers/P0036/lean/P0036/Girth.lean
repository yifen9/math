module

public import P0036.Theorems

@[expose] public section

universe u

namespace P0036

open B0073
open scoped ENNReal

theorem cor_girth_capacity (N : B0082.Network) (K : Type u) [Field K] [CharZero K] (g : ℕ)
    (hg : 2 ≤ g) (hS : 0 < Fintype.card N.S)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1) :
    N.linearCertificateRate K ≤
      ENNReal.ofReal ((∑ e, (N.cap e : ℝ)) / (((g : ℝ) - 1) * Fintype.card N.S)) := by
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hc => ?_
  have h := B0082.certificate_girth_bound N K k n hc g hcyc
  have h' : (((g - 1) * (k * Fintype.card N.S) : ℕ) : ℝ) ≤ ((n * ∑ e, N.cap e : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at h'
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hnr]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ hnr (mul_pos hg1 hSr)]
  nlinarith

theorem cor_session_reachable (N : B0082.Network) (K : Type*) [Field K] (k n : ℕ)
    (hc : N.CertifiesRate K k n) (hk : 0 < k) (i : N.S) :
    N.underlyingGraph.Reachable (N.src i) (N.snk i) := by
  have hQ : ∀ e, (N.ends e).1 ∈ {v | N.underlyingGraph.connectedComponentMk v =
      N.underlyingGraph.connectedComponentMk (N.src i)} ↔
      (N.ends e).2 ∈ {v | N.underlyingGraph.connectedComponentMk v =
      N.underlyingGraph.connectedComponentMk (N.src i)} := fun e =>
    B0082.Network.component_closed N _ e
  have h := (B0082.Network.src_mem_iff_snk_mem hQ hc hk i).1 rfl
  exact (SimpleGraph.ConnectedComponent.eq.1 h).symm

end P0036
