module

public import P0024.Avg

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061

universe u

variable {K : Type u} [Field K]

theorem cor_marginal_threshold {d : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (s + t ≤ 1 - c → 1 - v ≤ meanGain (wordKron A k) s t) ∧
        (1 + c ≤ s + t → meanGain (wordKron A k) s t ≤ v) := by
  obtain ⟨k₀, hk₀⟩ := kronNormRank_uniform hA hA' (mul_pos hc hv)
  refine ⟨k₀, fun k hk s t hs0 hs1 ht0 ht1 => ⟨fun hst => ?_, fun hst => ?_⟩⟩
  · have hsc1 : s + c ≤ 1 := by linarith
    have hval : |normExpRank (wordKron A k) (s + c) t - min (s + c + t) 1| ≤ c * v :=
      hk₀ k hk (s + c) t (by linarith) hsc1 ht0 ht1
    rw [min_eq_left (by linarith)] at hval
    have h2 := abs_le.mp hval
    have hup : normExpRank (wordKron A k) s t ≤ s + t :=
      (normExpRank_le_min (wordKron A k) hs0 hs1 ht0 ht1).trans (min_le_left _ _)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun u => normExpRank (wordKron A k) u t) (fun u => meanGain (wordKron A k) u t)
      (show s < s + c by linarith)
      (fun x _ => (hasDerivAt_normExpRank (wordKron A k) x t).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_normExpRank (wordKron A k) x t)
    have hb : meanGain (wordKron A k) ξ t ≤ meanGain (wordKron A k) s t :=
      meanGain_antitoneOn (wordKron A k) ht0 ht1 ⟨hs0, hs1⟩
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ hξ.1.le
    have heq : meanGain (wordKron A k) ξ t = (normExpRank (wordKron A k) (s + c) t -
        normExpRank (wordKron A k) s t) / (s + c - s) := hξeq
    have hc' : s + c - s = c := by ring
    rw [hc'] at heq
    have hξ1 : 1 - v ≤ meanGain (wordKron A k) ξ t := by
      rw [heq, le_div_iff₀ hc]
      linarith [h2.1]
    linarith
  · have hsc0 : 0 ≤ s - c := by linarith
    have hval : |normExpRank (wordKron A k) (s - c) t - min (s - c + t) 1| ≤ c * v :=
      hk₀ k hk (s - c) t hsc0 (by linarith) ht0 ht1
    rw [min_eq_right (by linarith)] at hval
    have h2 := abs_le.mp hval
    have hup : normExpRank (wordKron A k) s t ≤ 1 :=
      (normExpRank_le_min (wordKron A k) hs0 hs1 ht0 ht1).trans (min_le_right _ _)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun u => normExpRank (wordKron A k) u t) (fun u => meanGain (wordKron A k) u t)
      (show s - c < s by linarith)
      (fun x _ => (hasDerivAt_normExpRank (wordKron A k) x t).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_normExpRank (wordKron A k) x t)
    have hb : meanGain (wordKron A k) s t ≤ meanGain (wordKron A k) ξ t :=
      meanGain_antitoneOn (wordKron A k) ht0 ht1
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨hs0, hs1⟩ hξ.2.le
    have heq : meanGain (wordKron A k) ξ t = (normExpRank (wordKron A k) s t -
        normExpRank (wordKron A k) (s - c) t) / (s - (s - c)) := hξeq
    have hc' : s - (s - c) = c := by ring
    rw [hc'] at heq
    have hξ1 : meanGain (wordKron A k) ξ t ≤ v := by
      rw [heq, div_le_iff₀ hc]
      linarith [h2.1]
    linarith

end P0024
