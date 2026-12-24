module

public import P0020.Costs

@[expose] public section

namespace P0020

open Matrix B0059.Statements
open scoped Kronecker ENNReal

theorem cor_controlled_phase_cost :
    cost IsSEPStar controlledPhaseChannel = 7 ∧ cost IsLOCCChannel controlledPhaseChannel = 7 ∧
      ENNReal.ofReal (7 + 1 / 65536) ≤ cost IsLOStar controlledPhaseChannel ∧
      cost IsLOCCChannel controlledPhaseChannel < cost IsLOStar controlledPhaseChannel := by
  obtain ⟨m, c, Λ, hΛ, hdec, hsum⟩ := B0059.phase_upper
  have hup : cost IsLOCCChannel controlledPhaseChannel ≤ 7 := by
    have h := cost_le (N := controlledPhaseChannel) m c Λ hΛ hdec
    rwa [hsum, ENNReal.ofReal_ofNat] at h
  have hsl : cost IsSEPStar controlledPhaseChannel ≤ cost IsLOCCChannel controlledPhaseChannel :=
    cost_mono fun _ h => B0059.IsLOCCChannel.isSEPStar h
  have hsg : (7 : ℝ≥0∞) ≤ cost IsSEPStar controlledPhaseChannel := by
    have h : ENNReal.ofReal 7 ≤ cost IsSEPStar controlledPhaseChannel :=
      le_cost fun m c G hG hdec => B0059.phase_lower_sepStar m c G hG hdec
    rwa [ENNReal.ofReal_ofNat] at h
  have hlo : ENNReal.ofReal (7 + 1 / 65536) ≤ cost IsLOStar controlledPhaseChannel :=
    le_cost fun m c G hG hdec => B0059.phase_lower_loStar m c G hG hdec
  have h7 : ENNReal.ofReal 7 < ENNReal.ofReal (7 + 1 / 65536) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at h7
  have hL : cost IsLOCCChannel controlledPhaseChannel = 7 := le_antisymm hup (hsg.trans hsl)
  refine ⟨le_antisymm (hsl.trans hup) hsg, hL, hlo, ?_⟩
  rw [hL]
  exact h7.trans_le hlo

theorem cor_sepStar_cost_le_locc {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (N : Op (A × B)) : cost IsSEPStar N ≤ cost IsLOCCChannel N :=
  cost_mono fun _ h => B0059.IsLOCCChannel.isSEPStar h

theorem separable_of_kraus {A B T : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype T] {G : Op (A × B)} (P : T → Matrix A A ℂ) (Q : T → Matrix B B ℂ)
    (hG : ∀ X, G X = ∑ t, B0059.Ad (P t ⊗ₖ Q t) X)
    (hc : ∑ t, ((P t)ᴴ * P t) ⊗ₖ ((Q t)ᴴ * Q t) = 1) :
    ∃ (n : ℕ) (P' : Fin n → Matrix A A ℂ) (Q' : Fin n → Matrix B B ℂ),
      (∀ X, G X = ∑ t, (P' t ⊗ₖ Q' t) * X * (P' t ⊗ₖ Q' t)ᴴ) ∧
        ∑ t, ((P' t)ᴴ * P' t) ⊗ₖ ((Q' t)ᴴ * Q' t) = 1 :=
  ⟨Fintype.card T, fun l => P ((Fintype.equivFin T).symm l),
    fun l => Q ((Fintype.equivFin T).symm l),
    fun X => (hG X).trans
      (Equiv.sum_comp (Fintype.equivFin T).symm fun t => B0059.Ad (P t ⊗ₖ Q t) X).symm,
    (Equiv.sum_comp (Fintype.equivFin T).symm
      fun t => ((P t)ᴴ * P t) ⊗ₖ ((Q t)ᴴ * Q t)).trans hc⟩

theorem cor_locc_separable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {G : Op (A × B)} (h : IsLOCCChannel G) :
    ∃ (n : ℕ) (P : Fin n → Matrix A A ℂ) (Q : Fin n → Matrix B B ℂ),
      (∀ X, G X = ∑ t, (P t ⊗ₖ Q t) * X * (P t ⊗ₖ Q t)ᴴ) ∧
        ∑ t, ((P t)ᴴ * P t) ⊗ₖ ((Q t)ᴴ * Q t) = 1 := by
  obtain ⟨p, q, Λ, a, b, hΛ, ha, hb, hG⟩ := h
  obtain ⟨n, P, Q, hK, hc⟩ := B0059.IsLOCC.hasKraus hΛ
  have ha' : B0059.sqNorm a = 1 := ha
  have hb' : B0059.sqNorm b = 1 := hb
  refine separable_of_kraus
    (fun t : Fin n × Fin p × Fin q => B0059.rowSel t.2.1 (P t.1 * B0059.embedVec (A := A) a))
    (fun t => B0059.rowSel t.2.2 (Q t.1 * B0059.embedVec (A := B) b)) (fun X => ?_) ?_
  · rw [hG X, hK, B0059.traceAnc_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [B0059.embedAnc_eq_ad, B0059.ad_ad, ← mul_kronecker_mul, B0059.traceAnc_ad_kron,
      Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]
    dsimp only
    have e : ∀ ρ, ∑ y : Fin p × Fin q,
        ((B0059.rowSel y.1 (P ρ * B0059.embedVec (A := A) a))ᴴ *
            B0059.rowSel y.1 (P ρ * B0059.embedVec (A := A) a)) ⊗ₖ
          ((B0059.rowSel y.2 (Q ρ * B0059.embedVec (A := B) b))ᴴ *
            B0059.rowSel y.2 (Q ρ * B0059.embedVec (A := B) b)) =
        (B0059.embedVec (A := A) a ⊗ₖ B0059.embedVec (A := B) b)ᴴ *
          (((P ρ)ᴴ * P ρ) ⊗ₖ ((Q ρ)ᴴ * Q ρ)) *
          (B0059.embedVec (A := A) a ⊗ₖ B0059.embedVec (A := B) b) := by
      intro ρ
      rw [Fintype.sum_prod_type]
      dsimp only
      simp only [← B0059.kronecker_sum, ← B0059.sum_kronecker, B0059.sum_rowSel_gram]
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [e]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc, Matrix.mul_one, conjTranspose_kronecker,
      ← mul_kronecker_mul, B0059.embedVec_gram, B0059.embedVec_gram, ha', hb']
    simp

theorem cor_resource_cost {A B A' B' ι R : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype R]
    (Λ : Op ((A × A') × (B × B'))) (hΛ : IsLOCC Λ)
    (krausA : R → Matrix (A × A') (A × A') ℂ) (krausB : R → Matrix (B × B') (B × B') ℂ)
    (hK : ∀ X, Λ X = ∑ ρ, (krausA ρ ⊗ₖ krausB ρ) * X * (krausA ρ ⊗ₖ krausB ρ)ᴴ)
    (iA : ι → A') (iB : ι → B') (hiA : Function.Injective iA) (hiB : Function.Injective iB)
    (oA : A') (oB : B') (U : Matrix (A × B) (A × B) ℂ) (c : R → ℂ) (hc : ∑ ρ, ‖c ρ‖ ^ 2 = 1)
    (hrec : ∀ ρ x y ξA ξB, (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ *
        ∑ u, krausA ρ ξA (x, iA u) * krausB ρ ξB (y, iB u) =
      c ρ * U (ξA.1, ξB.1) (x, y) * (if ξA.2 = oA ∧ ξB.2 = oB then 1 else 0)) :
    cost IsLOCCChannel (fun X => U * X * Uᴴ) ≤ ENNReal.ofReal (2 * Fintype.card ι - 1) := by
  obtain ⟨m, c', Λ', hΛ', hdec, hsum⟩ :=
    B0059.resource_decomposition Λ hΛ krausA krausB hK iA iB hiA hiB oA oB U c hc hrec
  have h := cost_le (N := fun X => U * X * Uᴴ) m c' Λ' hΛ' hdec
  rwa [hsum] at h

end P0020
