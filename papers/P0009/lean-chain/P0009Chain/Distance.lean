module

public import P0009Chain.Theorems
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace P0009Chain

open Matrix B0085 B0085.Statements B0031.Statements B0048.Statements
open scoped ComplexOrder MatrixOrder

section Distance

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def traceNorm (A : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace.re

noncomputable def traceDistance (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2 + |ρ.trace.re - σ.trace.re| / 2

theorem max_add_max_neg_eq_abs (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]

theorem max_sub_max_neg_eq (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

theorem abs_sub_max_neg_eq (x : ℝ) : |x| - max (-x) 0 = max x 0 := by
  rw [← max_add_max_neg_eq_abs, add_sub_cancel_right]

theorem sign_mul_self_eq_abs (x : ℝ) :
    (B0085.heaviside x - B0085.heaviside (-x)) * x = |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h' : 0 < -x := by linarith
    simp only [B0085.heaviside, h', not_lt.mpr h.le, ↓reduceIte, abs_of_neg h]
    ring
  · subst h
    simp [B0085.heaviside]
  · simp only [B0085.heaviside, h, not_lt.mpr (by linarith : -x ≤ 0), ↓reduceIte,
      abs_of_pos h]
    ring

theorem traceNorm_eq_sum_abs {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ k, |hX.eigenvalues k| := by
  have hb : (hX.cfc (fun x => |x|)).PosSemidef :=
    B0085.posSemidef_cfc hX fun _ => abs_nonneg _
  have hbb : hX.cfc (fun x => |x|) * hX.cfc (fun x => |x|) = Xᴴ * X := by
    rw [B0085.cfc_mul_cfc, hX.eq]
    have e : hX.cfc (fun x => x) * hX.cfc (fun x => x) = X * X := by rw [B0085.cfc_id_eq]
    rw [← e, B0085.cfc_mul_cfc]
    exact B0085.cfc_congr_eigenvalues _ fun k => abs_mul_abs_self _
  rw [traceNorm, CFC.sqrt_unique hbb (Matrix.nonneg_iff_posSemidef.mpr hb)]
  exact (B0085.sum_eigenvalues_eq_re_trace hX (fun x => |x|)).symm

theorem re_trace_mul_le_traceNorm {X Q₁ Q₂ : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (h₁ : Q₁.PosSemidef) (h₁' : (1 - Q₁).PosSemidef) (h₂ : Q₂.PosSemidef)
    (h₂' : (1 - Q₂).PosSemidef) : ((Q₁ - Q₂) * X).trace.re ≤ traceNorm X := by
  have hP : (hX.cfc (fun x => max x 0)).PosSemidef :=
    B0085.posSemidef_cfc hX fun _ => le_max_right _ _
  have hN : (hX.cfc (fun x => max (-x) 0)).PosSemidef :=
    B0085.posSemidef_cfc hX fun _ => le_max_right _ _
  have e : X = hX.cfc (fun x => max x 0) - hX.cfc (fun x => max (-x) 0) := by
    rw [← B0085.cfc_sub]
    exact (B0085.cfc_id_eq hX).symm.trans
      (B0085.cfc_congr_eigenvalues hX fun k => (max_sub_max_neg_eq _).symm)
  have hs : traceNorm X = (hX.cfc (fun x => max x 0)).trace.re +
      (hX.cfc (fun x => max (-x) 0)).trace.re := by
    rw [traceNorm_eq_sum_abs hX, ← B0085.sum_eigenvalues_eq_re_trace,
      ← B0085.sum_eigenvalues_eq_re_trace, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (max_add_max_neg_eq_abs _).symm
  generalize hX.cfc (fun x => max x 0) = P at hP e hs
  generalize hX.cfc (fun x => max (-x) 0) = N at hN e hs
  rw [hs, e]
  have a1 := re_trace_nonneg_of_mul h₁' hP
  have a2 := re_trace_nonneg_of_mul h₁ hN
  have a3 := re_trace_nonneg_of_mul h₂ hP
  have a4 := re_trace_nonneg_of_mul h₂' hN
  simp only [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at a1 a4
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

theorem re_trace_sub_sqrt_sq_le {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((hA.1.cfc Real.sqrt - hB.1.cfc Real.sqrt) *
      (hA.1.cfc Real.sqrt - hB.1.cfc Real.sqrt)).trace.re ≤ traceNorm (A - B) := by
  have haa := B0085.cfc_sqrt_mul_self hA
  have hbb := B0085.cfc_sqrt_mul_self hB
  have ha := B0085.posSemidef_cfc_sqrt hA
  have hb := B0085.posSemidef_cfc_sqrt hB
  generalize hA.1.cfc Real.sqrt = a at *
  generalize hB.1.cfc Real.sqrt = b at *
  subst haa hbb
  have hX : (a - b).IsHermitian := ha.1.sub hb.1
  have hXX : hX.cfc (fun x => x) = a - b := B0085.cfc_id_eq hX
  have hP := B0085.posSemidef_cfc hX (f := fun x => max x 0) fun _ => le_max_right _ _
  have hN := B0085.posSemidef_cfc hX (f := fun x => max (-x) 0) fun _ => le_max_right _ _
  have hQ₁ := B0085.posSemidef_cfc hX (f := B0085.heaviside) fun _ => B0085.heaviside_nonneg _
  have hQ₂ := B0085.posSemidef_cfc hX (f := fun x => B0085.heaviside (-x))
    fun _ => B0085.heaviside_nonneg _
  have hQ₁' : (1 - hX.cfc B0085.heaviside).PosSemidef :=
    B0085.posSemidef_one_sub_cfc_heaviside hX
  have hQ₂' : (1 - hX.cfc (fun x => B0085.heaviside (-x))).PosSemidef := by
    rw [← B0085.cfc_const_one hX]
    exact B0085.posSemidef_cfc_sub hX fun _ => B0085.heaviside_le_one _
  have key := re_trace_mul_le_traceNorm (hA.1.sub hB.1) hQ₁ hQ₁' hQ₂ hQ₂'
  have hSdef : hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) =
      hX.cfc B0085.heaviside - hX.cfc (fun x => B0085.heaviside (-x)) :=
    B0085.cfc_sub hX _ _
  have hSabs : hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) * (a - b) =
      hX.cfc (fun x => |x|) := by
    have e : hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) *
        hX.cfc (fun x => x) = hX.cfc (fun x => |x|) := by
      rw [B0085.cfc_mul_cfc]
      exact B0085.cfc_congr_eigenvalues hX fun k => sign_mul_self_eq_abs _
    rwa [hXX] at e
  have hcomm : (a - b) * hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) =
      hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) * (a - b) := by
    have e : hX.cfc (fun x => x) * hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) =
        hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) * hX.cfc (fun x => x) := by
      rw [B0085.cfc_mul_cfc, B0085.cfc_mul_cfc]
      exact B0085.cfc_congr_eigenvalues hX fun k => mul_comm _ _
    rwa [hXX] at e
  have habs : hX.cfc (fun x => |x|) - hX.cfc (fun x => max (-x) 0) =
      hX.cfc (fun x => max x 0) := by
    rw [← B0085.cfc_sub]
    exact B0085.cfc_congr_eigenvalues hX fun k => abs_sub_max_neg_eq _
  have hD : hX.cfc (fun x => max x 0) - hX.cfc (fun x => max (-x) 0) = a - b := by
    rw [← B0085.cfc_sub]
    exact (B0085.cfc_congr_eigenvalues hX fun k => max_sub_max_neg_eq _).trans hXX
  have hSX : hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) * (a - b) =
      hX.cfc (fun x => max x 0) + hX.cfc (fun x => max (-x) 0) := by
    rw [hSabs, ← habs, sub_add_cancel]
  rw [← hSdef, trace_mul_comm] at key
  generalize hX.cfc (fun x => B0085.heaviside x - B0085.heaviside (-x)) = S at hSX hcomm key
  generalize hX.cfc (fun x => max x 0) = P at hP hSX hD
  generalize hX.cfc (fun x => max (-x) 0) = N at hN hSX hD
  have e2 : (a * a - b * b) * S + (a * a - b * b) * S =
      (a - b) * (a + b) * S + (a + b) * (a - b) * S := by noncomm_ring
  have e4 : ((a * a - b * b) * S).trace = (S * (a - b) * (a + b)).trace := by
    have t := congrArg Matrix.trace e2
    rw [trace_add, trace_add, trace_mul_cycle (a - b) (a + b) S, Matrix.mul_assoc (a + b), hcomm,
      trace_mul_comm (a + b) (S * (a - b))] at t
    linear_combination t / 2
  have hPY : (P * (a + b)).trace.re = (P * (a - b)).trace.re + (P * (b + b)).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.mul_add, show a - b + (b + b) = a + b by abel]
  have hNY : (N * (a + b)).trace.re = -(N * (a - b)).trace.re + (N * (a + a)).trace.re := by
    rw [← Complex.neg_re, ← trace_neg, ← Matrix.mul_neg, ← Complex.add_re, ← trace_add,
      ← Matrix.mul_add, show -(a - b) + (a + a) = a + b by abel]
  have hPN : (P * (a - b)).trace.re - (N * (a - b)).trace.re =
      ((a - b) * (a - b)).trace.re := by
    rw [← Complex.sub_re, ← trace_sub, ← Matrix.sub_mul, hD]
  have hT : ((a * a - b * b) * S).trace.re =
      (P * (a + b)).trace.re + (N * (a + b)).trace.re := by
    rw [e4, hSX, Matrix.add_mul, trace_add, Complex.add_re]
  have h3 := re_trace_nonneg_of_mul hP (hb.add hb)
  have h4 := re_trace_nonneg_of_mul hN (ha.add ha)
  linarith

theorem one_sub_fidelity_le_traceDistance {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h1 : ρ.trace.re = 1) (h2 : σ.trace.re ≤ 1) :
    1 - fidelity ρ σ ≤ traceDistance ρ σ := by
  have hF : (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt).trace.re ≤ fidelity ρ σ := by
    have h := B0085.norm_trace_le_fidelity hρ hσ (B0085.cfc_sqrt_mul_conjTranspose hρ)
      (B0085.cfc_sqrt_mul_conjTranspose hσ)
    rw [B0085.conjTranspose_cfc] at h
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h)
  have hPS := re_trace_sub_sqrt_sq_le hρ hσ
  have haa := B0085.cfc_sqrt_mul_self hρ
  have hbb := B0085.cfc_sqrt_mul_self hσ
  generalize hρ.1.cfc Real.sqrt = a at hF hPS haa
  generalize hσ.1.cfc Real.sqrt = b at hF hPS hbb
  have e : ((a - b) * (a - b)).trace =
      ρ.trace + σ.trace - ((a * b).trace + (a * b).trace) := by
    rw [show (a - b) * (a - b) = a * a + b * b - (a * b + b * a) by noncomm_ring, trace_sub,
      trace_add, trace_add, trace_mul_comm b a, haa, hbb]
  rw [e, Complex.sub_re, Complex.add_re, Complex.add_re] at hPS
  rw [traceDistance, h1, abs_of_nonneg (by linarith)]
  linarith

end Distance

theorem cor_cond_trace_distance (normalized : Bool) (ε L : ℝ) (n : ℕ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hn : 2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) ≤ n)
    (hL : 2000 * (L + if normalized then Real.log 2 else 0) ≤ n)
    (σ : Matrix (BitTriple n) (BitTriple n) ℂ) (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hAB : smoothMinEntropy normalized ε (marginalAB (rhoPow n)) - (L : EReal) ≤
      condMinEntropy (marginalAB σ))
    (hAC : smoothMinEntropy normalized ε (marginalAC (rhoPow n)) - (L : EReal) ≤
      condMinEntropy (marginalAC σ)) :
    1 - Real.exp (-(n : ℝ) / 4000000) ≤ traceDistance (rhoPow n) σ := by
  have hF := B0085.R0189 normalized ε L n hε0 hε1 hn hL σ hσ htr hAB hAC
  have h := one_sub_fidelity_le_traceDistance (posSemidef_rhoPow n) hσ (trace_rhoPow n) htr
  linarith

end P0009Chain
