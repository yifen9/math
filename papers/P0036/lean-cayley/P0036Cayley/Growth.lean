module

public import P0036Cayley.Sandwich

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped ENNReal

theorem one_le_certificateFieldSize {p : ℕ} (hp : p.Prime) : 1 ≤ certificateFieldSize p := by
  unfold certificateFieldSize
  exact Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 (pow_ne_zero _ hp.ne_zero))

theorem log_certificateFieldSize_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ Real.log (certificateFieldSize p) :=
  Real.log_nonneg (by exact_mod_cast one_le_certificateFieldSize hp)

theorem one_le_of_rate_chain {N : Network} {F : Type} [Field F] (hC : N.CertifiesRate F 1 1)
    {B : ℝ} (hB : N.fractionalFlowRate ≤ ENNReal.ofReal B) :
    1 ≤ 20 * ((Nat.log 2 N.terminals.card : ℝ) + 1) * B := by
  have hκ : (0 : ℝ) ≤ 20 * ((Nat.log 2 N.terminals.card : ℝ) + 1) := by positivity
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (20 * ((Nat.log 2 N.terminals.card : ℝ) + 1)) *
      ENNReal.ofReal B :=
    (one_le_rate_of_certifies hC).trans
      ((B0128.Network.linearCertificateRate_le_flow N F).trans (by gcongr))
  rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_one] at h1
  by_contra hlt
  push Not at hlt
  exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 hlt))

theorem cor_growth_separation (p : ℕ) [Fact p.Prime] (j : ℕ) : ∃ N : Network,
    N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
    (∀ v, N.degree v ≤ certificateFieldSize p) ∧ j + 3 ≤ Fintype.card N.V ∧
    N.CertifiesRate (GaloisField p (2 * Nat.clog p 5)) 1 1 ∧
    N.fractionalFlowRate ≤ ENNReal.ofReal (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
      (3 + 4 * Real.log (certificateFieldSize p)) / Real.log (Fintype.card N.V)) ∧
    (∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
      ENNReal.ofReal (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        (3 + 4 * Real.log (certificateFieldSize p)) / Real.log (Fintype.card N.V))) ∧
    N.terminals.card ≤ Fintype.card N.V ∧
    Real.log (Fintype.card N.V) ≤ 40 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
      (3 + 4 * Real.log (certificateFieldSize p)) * (Nat.log 2 N.terminals.card + 1) := by
  obtain ⟨N, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := thm_separation.{u} p j
  refine ⟨N, h1, h2, h3, h4, h5, h6, h7, h8, h9, Finset.card_le_univ _, ?_⟩
  have hV : (1 : ℝ) < Fintype.card N.V := by
    have : (3 : ℝ) ≤ Fintype.card N.V := by exact_mod_cast (show 3 ≤ Fintype.card N.V by omega)
    linarith
  have hL : 0 < Real.log (Fintype.card N.V) := Real.log_pos hV
  have h := one_le_of_rate_chain h7 h8
  rw [mul_div_assoc', le_div_iff₀ hL, one_mul] at h
  calc Real.log (Fintype.card N.V) ≤ _ := h
    _ = _ := by ring

theorem cor_terminals_unbounded (p : ℕ) [hp : Fact p.Prime] (T : ℕ) : ∃ N : Network,
    N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
    (∀ v, N.degree v ≤ certificateFieldSize p) ∧
    N.CertifiesRate (GaloisField p (2 * Nat.clog p 5)) 1 1 ∧
    N.fractionalFlowRate ≤ ENNReal.ofReal (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
      (3 + 4 * Real.log (certificateFieldSize p)) / Real.log (Fintype.card N.V)) ∧
    (∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
      ENNReal.ofReal (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        (3 + 4 * Real.log (certificateFieldSize p)) / Real.log (Fintype.card N.V))) ∧
    T < N.terminals.card := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 40 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
      (3 + 4 * Real.log (certificateFieldSize p)) := ⟨_, rfl⟩
  have hq := log_certificateFieldSize_nonneg hp.out
  have hD0 : 0 < D := by
    rw [hD]
    exact mul_pos (by positivity) (by linarith)
  obtain ⟨N, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h10⟩ :=
    cor_growth_separation.{u} p ⌈Real.exp (D * (Nat.log 2 T + 1))⌉₊
  refine ⟨N, h1, h2, h3, h4, h5, h7, h8, h9, ?_⟩
  by_contra hT
  push Not at hT
  have hlog : ((Nat.log 2 N.terminals.card : ℕ) : ℝ) ≤ Nat.log 2 T := by
    exact_mod_cast Nat.log_mono_right hT
  have hc := Nat.le_ceil (Real.exp (D * (Nat.log 2 T + 1)))
  have hV : Real.exp (D * (Nat.log 2 T + 1)) < Fintype.card N.V := by
    have : ((⌈Real.exp (D * (Nat.log 2 T + 1))⌉₊ + 3 : ℕ) : ℝ) ≤ Fintype.card N.V := by
      exact_mod_cast h6
    push_cast at this
    linarith
  have hlt : D * (Nat.log 2 T + 1) < Real.log (Fintype.card N.V) :=
    (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (D * (Nat.log 2 T + 1))])).2 hV
  have hmono : D * ((Nat.log 2 N.terminals.card : ℝ) + 1) ≤ D * (Nat.log 2 T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have h10' : Real.log (Fintype.card N.V) ≤ D * ((Nat.log 2 N.terminals.card : ℝ) + 1) := by
    rw [hD]
    exact h10
  linarith

end P0036Cayley
