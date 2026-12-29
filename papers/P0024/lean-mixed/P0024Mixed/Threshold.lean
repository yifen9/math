module

public import P0024Mixed.Consequences

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements

universe u

theorem secant_threshold {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (C : Matrix ι ι K) {U c : ℝ} (hc : 0 < c)
    (hU : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      min (s + t) 1 - B0061.normExpRank C s t ≤ U)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s + t ≤ 1 - c → 1 - U / c ≤ B0061.meanGain C s t) ∧
      (1 + c ≤ s + t → B0061.meanGain C s t ≤ U / c) := by
  refine ⟨fun hst => ?_, fun hst => ?_⟩
  · have hsc1 : s + c ≤ 1 := by linarith
    have hval := hU (s + c) t (by linarith) hsc1 ht0 ht1
    rw [min_eq_left (by linarith)] at hval
    have hup : B0061.normExpRank C s t ≤ s + t :=
      (B0061.normExpRank_le_min C hs0 hs1 ht0 ht1).trans (min_le_left _ _)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun u => B0061.normExpRank C u t) (fun u => B0061.meanGain C u t)
      (show s < s + c by linarith)
      (fun x _ => (B0061.hasDerivAt_normExpRank C x t).continuousAt.continuousWithinAt)
      (fun x _ => B0061.hasDerivAt_normExpRank C x t)
    have hb : B0061.meanGain C ξ t ≤ B0061.meanGain C s t :=
      B0061.meanGain_antitoneOn C ht0 ht1 ⟨hs0, hs1⟩
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ hξ.1.le
    have heq : B0061.meanGain C ξ t = (B0061.normExpRank C (s + c) t -
        B0061.normExpRank C s t) / (s + c - s) := hξeq
    have hc' : s + c - s = c := by ring
    rw [hc'] at heq
    have hξ1 : 1 - U / c ≤ B0061.meanGain C ξ t := by
      rw [heq, le_div_iff₀ hc, sub_mul, one_mul, div_mul_cancel₀ U hc.ne']
      linarith
    linarith
  · have hsc0 : 0 ≤ s - c := by linarith
    have hval := hU (s - c) t hsc0 (by linarith) ht0 ht1
    rw [min_eq_right (by linarith)] at hval
    have hup : B0061.normExpRank C s t ≤ 1 :=
      (B0061.normExpRank_le_min C hs0 hs1 ht0 ht1).trans (min_le_right _ _)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun u => B0061.normExpRank C u t) (fun u => B0061.meanGain C u t)
      (show s - c < s by linarith)
      (fun x _ => (B0061.hasDerivAt_normExpRank C x t).continuousAt.continuousWithinAt)
      (fun x _ => B0061.hasDerivAt_normExpRank C x t)
    have hb : B0061.meanGain C s t ≤ B0061.meanGain C ξ t :=
      B0061.meanGain_antitoneOn C ht0 ht1
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨hs0, hs1⟩ hξ.2.le
    have heq : B0061.meanGain C ξ t = (B0061.normExpRank C s t -
        B0061.normExpRank C (s - c) t) / (s - (s - c)) := hξeq
    have hc' : s - (s - c) = c := by ring
    rw [hc'] at heq
    have hξ1 : B0061.meanGain C ξ t ≤ U / c := by
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    linarith

theorem cor_mixed_threshold (D : ℕ) {K : Type u} [Field K] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) {c : ℝ} (hc : 0 < c) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s + t ≤ 1 - c → 1 - 6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
        Real.sqrt (Real.log (2 + nonMonomialCount A)) / c ≤ B0061.meanGain (kronProd A) s t) ∧
      (1 + c ≤ s + t → B0061.meanGain (kronProd A) s t ≤ 6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D /
        Real.sqrt (Real.log (2 + nonMonomialCount A)) / c) :=
  secant_threshold (kronProd A) hc
    (fun _ _ hs0 hs1 ht0 ht1 => (cor_mixed_profile D A hd hA hs0 hs1 ht0 ht1).2)
    hs0 hs1 ht0 ht1

theorem cor_power_threshold {K : Type u} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) (hA' : ¬ IsMonomial A) (k : ℕ) {c : ℝ} (hc : 0 < c) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (s + t ≤ 1 - c → 1 - 6000 * ((d : ℝ) + 1) ^ 2 * 2 ^ d / Real.sqrt (Real.log (2 + k)) / c ≤
        B0061.meanGain (B0061.wordKron A k) s t) ∧
      (1 + c ≤ s + t → B0061.meanGain (B0061.wordKron A k) s t ≤
        6000 * ((d : ℝ) + 1) ^ 2 * 2 ^ d / Real.sqrt (Real.log (2 + k)) / c) :=
  secant_threshold (B0061.wordKron A k) hc
    (fun _ _ hs0 hs1 ht0 ht1 => (cor_power_profile hA hA' k hs0 hs1 ht0 ht1).2)
    hs0 hs1 ht0 ht1

end P0024Mixed
