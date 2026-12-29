module

public import P0036Cayley.Rates

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

theorem rate_le_girth_capacity (N : Network) (K : Type u) [Field K] [CharZero K] (g : ℕ)
    (hg : 2 ≤ g)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1) (hS : 0 < Fintype.card N.S) :
    N.linearCertificateRate K ≤
      ENNReal.ofReal ((∑ e, (N.cap e : ℝ)) / (((g : ℝ) - 1) * Fintype.card N.S)) := by
  unfold B0082.Network.linearCertificateRate
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hC => ?_
  have hb := B0082.certificate_girth_bound N K k n hC g hcyc
  rw [natCast_div_eq_ofReal k n hn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg' : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS' : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  rw [div_le_div_iff₀ hn' (mul_pos hg' hS')]
  have h : (((g - 1) * (k * Fintype.card N.S) : ℕ) : ℝ) ≤ ((n * ∑ e, N.cap e : ℕ) : ℝ) := by
    exact_mod_cast hb
  push_cast [Nat.cast_sub (show 1 ≤ g by omega)] at h
  linarith

theorem cor_girth_capacity (N : Network) (K : Type u) [Field K] [CharZero K] (g : ℕ)
    (hg : 2 ≤ g)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1) (hS : 0 < Fintype.card N.S) :
    N.fractionalFlowRate ≤
      ENNReal.ofReal ((∑ e, (N.cap e : ℝ)) / (((g : ℝ) - 1) * Fintype.card N.S)) ∧
    N.linearCertificateRate K ≤
      ENNReal.ofReal ((∑ e, (N.cap e : ℝ)) / (((g : ℝ) - 1) * Fintype.card N.S)) :=
  ⟨(B0128.fractionalFlowRate_le_linearCertificateRate N ℚ).trans
      (rate_le_girth_capacity N ℚ g hg hcyc hS),
    rate_le_girth_capacity N K g hg hcyc hS⟩

theorem cor_session_reachable (N : Network) (K : Type*) [Field K] {k n : ℕ}
    (hC : N.CertifiesRate K k n) (hk : 0 < k) (i : N.S) :
    N.underlyingGraph.Reachable (N.src i) (N.snk i) := by
  classical
  have hQ : ∀ e, (N.ends e).1 ∈ {v | N.underlyingGraph.Reachable (N.src i) v} ↔
      (N.ends e).2 ∈ {v | N.underlyingGraph.Reachable (N.src i) v} := by
    intro e
    show N.underlyingGraph.Reachable (N.src i) (N.ends e).1 ↔
      N.underlyingGraph.Reachable (N.src i) (N.ends e).2
    by_cases he : (N.ends e).1 = (N.ends e).2
    · rw [he]
    · have hadj := B0082.Network.adj_of_ends N he
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  exact (B0082.Network.src_mem_iff_snk_mem hQ hC hk i).1 (SimpleGraph.Reachable.refl _)

end P0036Cayley
