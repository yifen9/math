module

public import B0128
public import P0036Cayley.Theorems

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

theorem natCast_div_eq_ofReal (k n : ℕ) (hn : 0 < n) :
    (k : ℝ≥0∞) / n = ENNReal.ofReal ((k : ℝ) / n) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

theorem one_le_rate_of_certifies {N : Network} {F : Type*} [Field F]
    (h : N.CertifiesRate F 1 1) : 1 ≤ N.linearCertificateRate F := by
  unfold B0082.Network.linearCertificateRate
  refine le_iSup_of_le 1 (le_iSup_of_le 1 (le_iSup_of_le one_pos (le_iSup_of_le h ?_)))
  simp

theorem fractionalFlowRate_eq_top {N : Network} (hS : IsEmpty N.S) :
    N.fractionalFlowRate = ⊤ := by
  have := hS
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hf : ∃ f, N.IsMulticommodityFlow (r : ℝ) f := by
    refine ⟨fun i => hS.elim' i, ?_⟩
    unfold B0073.Network.IsMulticommodityFlow
    refine ⟨fun i => hS.elim' i, fun e => ?_, fun i => hS.elim' i⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact Nat.cast_nonneg _
  unfold B0073.Network.fractionalFlowRate
  refine le_iSup_of_le (r : ℝ) (le_iSup_of_le r.2 (le_iSup_of_le hf ?_))
  rw [ENNReal.ofReal_coe_nnreal]

theorem nonempty_sessions {N : Network} (h : N.fractionalFlowRate ≠ ⊤) : Nonempty N.S := by
  by_contra hS
  exact h (fractionalFlowRate_eq_top (not_nonempty_iff.1 hS))

theorem rate_le_cut (N : Network) (K : Type u) [Field K] (A : Finset N.V)
    (hA : 0 < N.separatedSessions A) :
    N.linearCertificateRate K ≤
      ENNReal.ofReal ((N.cutCapacity A : ℝ) / N.separatedSessions A) := by
  unfold B0082.Network.linearCertificateRate
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hC => ?_
  have hcut := B0128.Network.certificate_cut_bound N K k n hC A
  rw [natCast_div_eq_ofReal k n hn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA' : (0 : ℝ) < N.separatedSessions A := by exact_mod_cast hA
  rw [div_le_div_iff₀ hn' hA']
  have h : ((k * N.separatedSessions A : ℕ) : ℝ) ≤ ((n * N.cutCapacity A : ℕ) : ℝ) := by
    exact_mod_cast hcut
  push_cast at h
  linarith

theorem separatedSessions_src {N : Network} (hL : N.HasLeafTerminals) (i : N.S) :
    N.separatedSessions {N.src i} = 1 := by
  unfold B0128.Network.separatedSessions
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hL.1 h1
    · exact absurd h2.symm (hL.2.2.1 i j)
  · rintro rfl
    exact Or.inl ⟨rfl, fun h => hL.2.2.1 _ _ h.symm⟩

theorem cutCapacity_src_le {N : Network} (hL : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1)
    (i : N.S) : N.cutCapacity {N.src i} ≤ 1 := by
  unfold B0128.Network.cutCapacity
  have hleaf := (hL.2.2.2 i).1
  unfold B0073.Network.IsLeaf at hleaf
  simp only [hcap, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← hleaf]
  apply Finset.card_le_card
  intro e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  tauto

theorem rate_le_one {N : Network} (K : Type u) [Field K] (hL : N.HasLeafTerminals)
    (hcap : ∀ e, N.cap e = 1) (i : N.S) : N.linearCertificateRate K ≤ 1 := by
  have hs := separatedSessions_src hL i
  have h := rate_le_cut N K {N.src i} (by rw [hs]; exact one_pos)
  rw [hs, Nat.cast_one, div_one] at h
  refine h.trans ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast cutCapacity_src_le hL hcap i)

theorem rate_eq_one {N : Network} {F : Type u} [Field F] (hC : N.CertifiesRate F 1 1)
    (hL : N.HasLeafTerminals) (hcap : ∀ e, N.cap e = 1) (hflow : N.fractionalFlowRate ≠ ⊤) :
    N.linearCertificateRate F = 1 := by
  obtain ⟨i⟩ := nonempty_sessions hflow
  exact le_antisymm (rate_le_one F hL hcap i) (one_le_rate_of_certifies hC)

end P0036Cayley
