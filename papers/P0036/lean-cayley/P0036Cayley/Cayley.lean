module

public import P0036Cayley.Growth
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

theorem div_le_bound_48 {s q : ℝ} {j Qc : ℕ} (hs : 0 ≤ s) (hq : 1 < q) (h3 : 3 ≤ Qc)
    (hQ : (Qc : ℝ) ≤ q ^ (32 * (j + 3))) :
    s / (j + 2) ≤ 48 * s * Real.log q / Real.log Qc := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hQ1 : (1 : ℝ) < Qc := by
    have : (3 : ℝ) ≤ Qc := by exact_mod_cast h3
    linarith
  have hlQ : 0 < Real.log Qc := Real.log_pos hQ1
  have hle : Real.log Qc ≤ (32 * (j + 3) : ℕ) * Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hQ
  push_cast at hle
  have hj : (0 : ℝ) < j + 2 := by positivity
  rw [div_le_div_iff₀ hj hlQ]
  have h1 : s * Real.log Qc ≤ s * ((32 * (j + 3)) * Real.log q) :=
    mul_le_mul_of_nonneg_left hle hs
  have h2 : (0 : ℝ) ≤ s * Real.log q := mul_nonneg hs hlq.le
  have hjr : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem log_le_girth {q : ℝ} {j Qc : ℕ} (hq : 1 < q) (h3 : 1 ≤ Qc)
    (hQ : (Qc : ℝ) ≤ q ^ (32 * (j + 3))) :
    Real.log Qc / (32 * Real.log q) ≤ j + 3 := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hle : Real.log Qc ≤ (32 * (j + 3) : ℕ) * Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h3) hQ
  push_cast at hle
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem cor_cayley (p : ℕ) (hp : p.Prime) :
    ∃ (Q : ℕ → Type) (_ : ∀ j, Group (Q j)) (_ : ∀ j, Fintype (Q j))
      (_ : ∀ j, DecidableEq (Q j)) (φ : ∀ j, FreeGroup (Fin (cayleyRank p + 1)) →* Q j),
      (∀ w, w ≠ 1 → ∃ j, φ j w ≠ 1) ∧ (∀ T : ℕ, ∃ j, T < Fintype.card (Q j)) ∧
      ∀ j, (∀ v, (translationNetwork (φ j)).degree v = 2 * cayleyRank p) ∧
        (((j + 3 : ℕ) : ℕ∞) ≤ (translationNetwork (φ j)).underlyingGraph.egirth) ∧
        Real.log (Fintype.card (Q j)) / (32 * Real.log (certificateFieldSize p)) ≤ j + 3 ∧
        (translationNetwork (φ j)).fractionalFlowRate ≤ ENNReal.ofReal
          (48 * cayleyRank p * Real.log (certificateFieldSize p) / Real.log (Fintype.card (Q j))) ∧
        (∀ (K : Type u) [Field K] [CharZero K],
          (translationNetwork (φ j)).linearCertificateRate K ≤ ENNReal.ofReal
            (48 * cayleyRank p * Real.log (certificateFieldSize p) /
              Real.log (Fintype.card (Q j)))) ∧
        ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = certificateFieldSize p ∧
          (translationNetwork (φ j)).CertifiesRate F 1 1 ∧
          ∀ (K : Type u) [Field K] [CharZero K],
            (translationNetwork (φ j)).linearCertificateRate K * ENNReal.ofReal ((j : ℝ) + 2) ≤
              (cayleyRank p : ℝ≥0∞) * (translationNetwork (φ j)).linearCertificateRate F := by
  obtain ⟨Q, iG, iF, iD, φ, -, -, -, htriv, hj⟩ := thm_cayley.{u} p hp
  refine ⟨Q, iG, iF, iD, φ, fun w hw => ?_, fun T => ⟨T, ?_⟩, fun j => ?_⟩
  · by_contra h
    push Not at h
    exact hw (htriv w h)
  · have := (hj T).2.1
    omega
  obtain ⟨-, h3, -, -, hdeg, hcyc, hle, ⟨F, iFF, iFt, hF, hC⟩, hflow, hK, -, -⟩ := hj j
  have hq1 : 1 < certificateFieldSize p := by
    rw [← hF]
    exact Fintype.one_lt_card
  have hq1' : (1 : ℝ) < certificateFieldSize p := by exact_mod_cast hq1
  have hb : (cayleyRank p : ℝ) / (j + 2) ≤
      48 * cayleyRank p * Real.log (certificateFieldSize p) / Real.log (Fintype.card (Q j)) :=
    div_le_bound_48 (Nat.cast_nonneg _) hq1' (by omega) (by exact_mod_cast hle)
  refine ⟨hdeg, ?_, log_le_girth hq1' (by omega) (by exact_mod_cast hle),
    hflow.trans (ENNReal.ofReal_le_ofReal hb),
    fun K _ _ => (hK K).trans (ENNReal.ofReal_le_ofReal hb), F, iFF, iFt, hF, hC, fun K _ _ => ?_⟩
  · refine SimpleGraph.le_egirth.2 fun _ w hw => ?_
    exact_mod_cast B0082.Network.girth_le_length_of_isCycle (translationNetwork (φ j)) hcyc w hw
  · have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    calc (translationNetwork (φ j)).linearCertificateRate K * ENNReal.ofReal ((j : ℝ) + 2) ≤
        ENNReal.ofReal ((cayleyRank p : ℝ) / (j + 2)) * ENNReal.ofReal ((j : ℝ) + 2) := by
          gcongr
          exact hK K
      _ = ENNReal.ofReal ((cayleyRank p : ℝ) / (j + 2) * ((j : ℝ) + 2)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = (cayleyRank p : ℝ≥0∞) := by
          rw [div_mul_cancel₀ _ hj2.ne', ENNReal.ofReal_natCast]
      _ = (cayleyRank p : ℝ≥0∞) * 1 := (mul_one _).symm
      _ ≤ (cayleyRank p : ℝ≥0∞) * (translationNetwork (φ j)).linearCertificateRate F := by
          gcongr
          exact one_le_rate_of_certifies hC

theorem cor_residually_p (p : ℕ) (hp : p.Prime) (w : FreeGroup (Fin (cayleyRank p + 1)))
    (hw : w ≠ 1) : ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (e : ℕ)
      (ψ : FreeGroup (Fin (cayleyRank p + 1)) →* Q), Fintype.card Q = p ^ e ∧ ψ w ≠ 1 := by
  obtain ⟨Q, iG, iF, _, φ, -, hcard, -, htriv, -⟩ := thm_cayley.{0} p hp
  have : ∃ j, φ j w ≠ 1 := by
    by_contra h
    push Not at h
    exact hw (htriv w h)
  obtain ⟨j, hj⟩ := this
  obtain ⟨e, he⟩ := hcard j
  exact ⟨Q j, iG j, iF j, e, φ j, he, hj⟩

theorem cor_free_lifts {F : Type*} [Field F] [DecidableEq F] {h : ℕ}
    (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (Y : List (NonzeroPair F × Bool)) (hred : FreeGroup.IsReduced Y) (hY : Y ≠ []) :
    letterProduct (Y.flatMap (letters h)) ≠ 1 := by
  intro h1
  obtain ⟨y, rest, rfl⟩ := List.exists_cons_of_ne_nil hY
  obtain ⟨hchain, hpos⟩ := letterTypes_mergedLetters hfrob hh y rest hred
  have hle := le_length_letterTypes _ hchain hpos
    ((letterTypes (mergedLetters h (y :: rest))).length + 1)
    (fun k _ a b => by rw [letterProduct_mergedLetters hfrob hh, h1])
  omega

end P0036Cayley
