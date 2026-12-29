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

theorem cor_cut_sandwich (N : Network) (K : Type u) [Field K] (i : N.S)
    (hi : N.src i ≠ N.snk i) :
    ∃ A : Finset N.V, 0 < N.separatedSessions A ∧
      (∀ B : Finset N.V, 0 < N.separatedSessions B →
        (N.cutCapacity A : ℝ) / N.separatedSessions A ≤
          (N.cutCapacity B : ℝ) / N.separatedSessions B) ∧
      N.fractionalFlowRate ≤ N.linearCertificateRate K ∧
      N.linearCertificateRate K ≤
        ENNReal.ofReal ((N.cutCapacity A : ℝ) / N.separatedSessions A) ∧
      ENNReal.ofReal ((N.cutCapacity A : ℝ) / N.separatedSessions A) ≤
        ENNReal.ofReal (20 * (Nat.log 2 N.terminals.card + 1)) * N.fractionalFlowRate := by
  classical
  set P : Finset (Finset N.V) := Finset.univ.filter fun A => 0 < N.separatedSessions A
    with hPdef
  have hsrc : 0 < N.separatedSessions {N.src i} := by
    unfold B0128.Network.separatedSessions
    refine Finset.card_pos.2 ⟨i, ?_⟩
    simp [hi.symm]
  have hP : P.Nonempty := ⟨{N.src i}, by simp [hPdef, hsrc]⟩
  obtain ⟨A, hAP, hmin⟩ :=
    P.exists_min_image (fun A => (N.cutCapacity A : ℝ) / N.separatedSessions A) hP
  have hA : 0 < N.separatedSessions A := (Finset.mem_filter.1 hAP).2
  refine ⟨A, hA, fun B hB => hmin B (by simp [hPdef, hB]),
    B0128.fractionalFlowRate_le_linearCertificateRate N K, rate_le_cut N K A hA, ?_⟩
  have hκ : (0 : ℝ) < 20 * (Nat.log 2 N.terminals.card + 1) := by positivity
  by_cases htop : N.fractionalFlowRate = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne']
    exact le_top
  · have hf : N.fractionalFlowRate = ENNReal.ofReal N.fractionalFlowRate.toReal :=
      (ENNReal.ofReal_toReal htop).symm
    rw [hf, ← ENNReal.ofReal_mul hκ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    push Not at hlt
    set κ : ℝ := 20 * (Nat.log 2 N.terminals.card + 1)
    set x : ℝ := (N.cutCapacity A : ℝ) / N.separatedSessions A
    have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hr : 0 ≤ x / κ := div_nonneg hx0 hκ.le
    have hno : ¬ ∃ g, N.IsMulticommodityFlow (x / κ) g := by
      rintro ⟨g, hg⟩
      have h1 : ENNReal.ofReal (x / κ) ≤ N.fractionalFlowRate := by
        unfold B0073.Network.fractionalFlowRate
        exact le_iSup_of_le (x / κ) (le_iSup_of_le hr (le_iSup_of_le ⟨g, hg⟩ le_rfl))
      rw [hf, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
      have h2 := (div_le_iff₀ hκ).1 h1
      rw [mul_comm] at h2
      linarith
    obtain ⟨B, hB⟩ := B0128.Network.exists_cut_of_not_flow N hr hno
    have hB' : (N.cutCapacity B : ℝ) < κ * (x / κ) * N.separatedSessions B := hB
    have hBpos : 0 < N.separatedSessions B := by
      rcases Nat.eq_zero_or_pos (N.separatedSessions B) with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero] at hB'
        exact absurd hB' (not_lt.2 (Nat.cast_nonneg _))
      · exact h0
    have hxB : x ≤ (N.cutCapacity B : ℝ) / N.separatedSessions B :=
      hmin B (by simp [hPdef, hBpos])
    have hsep : (0 : ℝ) < N.separatedSessions B := by exact_mod_cast hBpos
    rw [le_div_iff₀ hsep] at hxB
    rw [mul_div_cancel₀ x hκ.ne'] at hB'
    linarith

theorem cor_rate_one_separation (p : ℕ) [Fact p.Prime] (j : ℕ) : ∃ N : Network,
    N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
    (∀ v, N.degree v ≤ certificateFieldSize p) ∧ j + 3 ≤ Fintype.card N.V ∧
    N.CertifiesRate (GaloisField p (2 * Nat.clog p 5)) 1 1 ∧
    N.linearCertificateRate (GaloisField p (2 * Nat.clog p 5)) = 1 ∧
    N.fractionalFlowRate ≤ ENNReal.ofReal (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
      (3 + 4 * Real.log (certificateFieldSize p)) / Real.log (Fintype.card N.V)) ∧
    ∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
      ENNReal.ofReal (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        (3 + 4 * Real.log (certificateFieldSize p)) / Real.log (Fintype.card N.V)) := by
  obtain ⟨N, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := thm_separation.{u} p j
  exact ⟨N, h1, h2, h3, h4, h5, h6, h7,
    rate_eq_one h7 h4 h3 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h8), h8, h9⟩

theorem cor_rate_one_budget (p : ℕ) (hp : p.Prime) (M : ℕ)
    (hM : 4 * certificateFieldSize p ^ 16 ≤ M) :
    ∃ (N : Network) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = certificateFieldSize p ∧ N.CertifiesRate F 1 1 ∧
      N.linearCertificateRate F = 1 ∧
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      (∀ v, N.degree v ≤ certificateFieldSize p) ∧
      Fintype.card N.V ≤ M ∧
      N.fractionalFlowRate ≤ ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log M) ∧
      ∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
        ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
          Real.log (certificateFieldSize p) / Real.log M) := by
  obtain ⟨N, F, i1, i2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    thm_comparison.{u}.2 p hp M hM
  exact ⟨N, F, i1, i2, h1, h2,
    rate_eq_one h2 h6 h5 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h9),
    h3, h4, h5, h6, h7, h8, h9, h10⟩

end P0036Cayley
