module

public import P0020.Costs
public import Mathlib.LinearAlgebra.Matrix.Trace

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

theorem trace_traceAnc {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (Y : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    trace (traceAnc Y) = trace Y := by
  simp only [Matrix.trace, Matrix.diag, traceAnc, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem trace_isLOCC {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Λ : Op (α × β)} (hΛ : IsLOCC Λ) (Y : Matrix (α × β) (α × β) ℂ) :
    trace (Λ Y) = trace Y := by
  obtain ⟨n, P, Q, hK, hc⟩ := B0059.IsLOCC.hasKraus hΛ
  have e : ∀ ρ, trace (B0059.Ad (P ρ ⊗ₖ Q ρ) Y) =
      trace ((((P ρ)ᴴ * P ρ) ⊗ₖ ((Q ρ)ᴴ * Q ρ)) * Y) := by
    intro ρ
    rw [B0059.Ad, Matrix.trace_mul_cycle, conjTranspose_kronecker, ← mul_kronecker_mul]
  rw [hK, Matrix.trace_sum]
  simp only [e]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hc, Matrix.one_mul]

theorem trace_mul_matrixUnit {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (q p : ι) : trace (M * B0059.matrixUnit q p) = M p q := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, B0059.matrixUnit]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [ite_eq_left (show q = q ∧ p = p from ⟨rfl, rfl⟩), mul_one]
    · intro y _ hy
      have hn : ¬(y = q ∧ p = p) := fun h => hy h.1
      rw [ite_eq_right hn, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have hn : ¬(y = q ∧ x = p) := fun h => hx h.2
    rw [ite_eq_right hn, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem trace_ad_outMat {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] (oA : A')
    (oB : B') (Y : Matrix (A × B) (A × B) ℂ) :
    trace (B0059.Ad (B0059.outMat A B oA oB) Y) = trace Y := by
  rw [← trace_traceAnc (B0059.Ad (B0059.outMat A B oA oB) Y), B0059.traceAnc_ad_outMat]

theorem resVec_sqsum {A' B' ι : Type} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] [Fintype ι] [DecidableEq ι] [Nonempty ι] {iA : ι → A'} {iB : ι → B'}
    (hiA : Function.Injective iA) (hiB : Function.Injective iB) :
    ∑ i, ∑ j, B0059.resVec iA iB i j * star (B0059.resVec iA iB i j) = 1 := by
  have key : ∀ i j, B0059.resVec iA iB i j * star (B0059.resVec iA iB i j) =
      (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * ∑ u, if iA u = i ∧ iB u = j then
        star (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0 := by
    intro i j
    nth_rewrite 1 [B0059.resVec]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : iA u = i ∧ iB u = j
    · rw [ite_eq_left h, ite_eq_left h, one_mul, ← h.1, ← h.2, B0059.resVec_apply hiA hiB,
        ite_eq_left (rfl : u = u), mul_one]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have hsum : ∀ u : ι, ∑ i, ∑ j, (if iA u = i ∧ iB u = j then
      star (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0) =
        star (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ := by
    intro u
    rw [Finset.sum_eq_single (iA u)]
    · rw [Finset.sum_eq_single (iB u)]
      · exact ite_eq_left (show iA u = iA u ∧ iB u = iB u from ⟨rfl, rfl⟩)
      · intro j _ hj
        have hn : ¬(iA u = iA u ∧ iB u = j) := fun h => hj h.2.symm
        exact ite_eq_right hn
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have hn : ¬(iA u = i ∧ iB u = j) := fun h => hi h.1.symm
      exact ite_eq_right hn
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hs : (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * star (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ =
      ((Fintype.card ι : ℂ))⁻¹ := by
    rw [star_inv₀, B0059.star_ofReal', ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ∑ i, ∑ j, B0059.resVec iA iB i j * star (B0059.resVec iA iB i j)
      = ∑ i, ∑ j, ∑ u, (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * (if iA u = i ∧ iB u = j then
          star (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0) := by
        simp only [key, Finset.mul_sum]
    _ = ∑ i, ∑ u, ∑ j, (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * (if iA u = i ∧ iB u = j then
          star (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ u, ∑ i, ∑ j, (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * (if iA u = i ∧ iB u = j then
          star (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ else 0) := Finset.sum_comm
    _ = ∑ u : ι, ((Fintype.card ι : ℂ))⁻¹ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [← Finset.mul_sum]
        rw [hsum u, hs]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]

theorem trace_ad_resMat {A B A' B' ι : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {iA : ι → A'} {iB : ι → B'} (hiA : Function.Injective iA)
    (hiB : Function.Injective iB) (X : Matrix (A × B) (A × B) ℂ) :
    trace (B0059.Ad (B0059.resMat A B iA iB) X) = trace X := by
  have e : ∀ a b, ∑ i, ∑ j, X (a, b) (a, b) *
      (B0059.resVec iA iB i j * star (B0059.resVec iA iB i j)) = X (a, b) (a, b) := by
    intro a b
    simp only [← Finset.mul_sum]
    rw [resVec_sqsum hiA hiB, mul_one]
  simp only [Matrix.trace, Matrix.diag, B0059.ad_resMat_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => e a b

theorem resource_unitary {A B A' B' ι R : Type} [Fintype A] [DecidableEq A] [Fintype B]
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
    Uᴴ * U = 1 := by
  have hK' : ∀ X, Λ X = ∑ ρ, B0059.Ad (krausA ρ ⊗ₖ krausB ρ) X := hK
  have hKW : ∀ ρ, (krausA ρ ⊗ₖ krausB ρ) * B0059.resMat A B iA iB =
      c ρ • (B0059.outMat A B oA oB * U) := by
    intro ρ
    ext ζ w
    rw [B0059.kron_mul_resMat, hrec, Matrix.smul_apply, B0059.outMat_mul, smul_eq_mul]
    by_cases h : ζ.1.2 = oA ∧ ζ.2.2 = oB
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  have hc' : ∑ ρ, star (c ρ) * c ρ = 1 := by
    simp only [B0059.star_mul_self_eq]
    rw [← Complex.ofReal_sum, hc, Complex.ofReal_one]
  have hΛW : ∀ X, Λ (B0059.Ad (B0059.resMat A B iA iB) X) =
      B0059.Ad (B0059.outMat A B oA oB) (B0059.Ad U X) := by
    intro X
    rw [hK']
    simp only [B0059.ad_ad, hKW, B0059.ad_smul_left]
    rw [← Finset.sum_smul, hc', one_smul]
  have htr : ∀ X : Matrix (A × B) (A × B) ℂ, trace (Uᴴ * U * X) = trace X := by
    intro X
    have h1 := congrArg Matrix.trace (hΛW X)
    rw [trace_isLOCC hΛ, trace_ad_resMat hiA hiB, trace_ad_outMat, B0059.Ad,
      Matrix.trace_mul_cycle] at h1
    exact h1.symm
  ext p q
  have h1 := htr (B0059.matrixUnit q p)
  have h2 := trace_mul_matrixUnit (1 : Matrix (A × B) (A × B) ℂ) q p
  rw [Matrix.one_mul] at h2
  rw [trace_mul_matrixUnit, h2] at h1
  exact h1

end P0020
