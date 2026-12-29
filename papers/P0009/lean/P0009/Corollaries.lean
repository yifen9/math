module

public import B0031

public section

namespace P0009

open B0031 B0031.Statements Complex Matrix
open scoped ComplexOrder

theorem beta_pos : 0 < 2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi)) := by
  have h := eps_lt
  have e : (9 : ℝ) / 1000 * (1 / 1000000) / Real.pi = 9 / (10 ^ 9 * Real.pi) := by ring
  rw [e] at h
  linarith

theorem scaled_norm_le_of_le {c b : ℝ} (hc : 0 < c) {w : ℂ} (h : ‖w‖ ≤ c * b) :
    ‖(c : ℂ)⁻¹ * w‖ ≤ b := by
  rw [_root_.norm_mul, _root_.norm_inv, Complex.norm_of_nonneg hc.le]
  calc c⁻¹ * ‖w‖ ≤ c⁻¹ * (c * b) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    _ = b := inv_mul_cancel_left₀ hc.ne' b

theorem scaled_norm_eq_sqrt {O : ℝ} (hO : 0 < O) {w : ℂ} (hw : w = (O : ℂ)) :
    ‖(Real.sqrt O : ℂ)⁻¹ * w‖ = Real.sqrt O := by
  rw [hw, _root_.norm_mul, _root_.norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg O),
    Complex.norm_of_nonneg hO.le]
  calc (Real.sqrt O)⁻¹ * O = (Real.sqrt O)⁻¹ * (Real.sqrt O * Real.sqrt O) := by
        rw [Real.mul_self_sqrt hO.le]
    _ = Real.sqrt O := inv_mul_cancel_left₀ (Real.sqrt_pos.2 hO).ne' _

theorem overlap_beta {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hAB : (marginal cutAB σ * marginal cutAB σ).trace.re ≤ Real.exp (-(n * rate)))
    (hAC : (marginal cutAC σ * marginal cutAC σ).trace.re ≤ Real.exp (-(n * rate))) :
    (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤
      Real.exp (-(n * (2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi))))) := by
  rw [← ovl_zero n σ]
  obtain ⟨him, hre⟩ : (ovl n σ 0).im = 0 ∧ 0 ≤ (ovl n σ 0).re := by
    rw [ovl_zero n σ]
    exact quad_real hσ (statePow n)
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact (Real.exp_pos _).le
  · have hs : 0 < Real.sqrt (ovl n σ 0).re := Real.sqrt_pos.2 hpos
    have hov : ovl n σ 0 = ((ovl n σ 0).re : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, him])
    have hg : ∀ z : ℂ, ‖(Real.sqrt (ovl n σ 0).re : ℂ)⁻¹ * ovl n σ z‖ ≤
        Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2) :=
      fun z => scaled_norm_le_of_le hs (norm_ovl_le_growth hσ htr z)
    have hf : Differentiable ℂ (fun z => (Real.sqrt (ovl n σ 0).re : ℂ)⁻¹ * ovl n σ z) :=
      (ovl_differentiable n σ).const_mul (Real.sqrt (ovl n σ 0).re : ℂ)⁻¹
    have hdisc := disc_bound n (fun z => (Real.sqrt (ovl n σ 0).re : ℂ)⁻¹ * ovl n σ z) hf hg
      (fun z h₀ h₁ => strip_bound n _ hf hg
        (fun y => scaled_norm_le_of_le hs (norm_ovl_quarter_le hσ hAB y))
        (fun t ha hb => scaled_norm_le_of_le hs (norm_ovl_axis_le hσ hAC t ha hb)) z h₀ h₁)
    have hsE : Real.sqrt (ovl n σ 0).re ≤
        Real.exp (n * (-(63 / 200000000) + 9 / 1000 * (1 / 1000000) / Real.pi)) :=
      (scaled_norm_eq_sqrt hpos hov).symm.le.trans hdisc
    calc (ovl n σ 0).re = Real.sqrt (ovl n σ 0).re * Real.sqrt (ovl n σ 0).re :=
          (Real.mul_self_sqrt hre).symm
      _ ≤ Real.exp (n * (-(63 / 200000000) + 9 / 1000 * (1 / 1000000) / Real.pi)) *
            Real.exp (n * (-(63 / 200000000) + 9 / 1000 * (1 / 1000000) / Real.pi)) :=
          mul_self_le_mul_self (Real.sqrt_nonneg _) hsE
      _ = Real.exp (-(n * (2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi))))) := by
          rw [← Real.exp_add]
          congr 1
          ring

theorem marginal_real_smul (e : Pair → Pair → Word) {n : ℕ} (c : ℝ)
    (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal e (c • σ) = c • marginal e σ := by
  ext a a'
  simp only [marginal, Matrix.smul_apply, Finset.smul_sum]

theorem purity_real_smul {T : Type*} [Fintype T] (c : ℝ) (M : Matrix T T ℂ) :
    ((c • M) * (c • M)).trace.re = c * c * (M * M).trace.re := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul]

theorem quad_real_smul {V : Type*} [Fintype V] (c : ℝ) (σ : Matrix V V ℂ) (v : V → ℂ) :
    (star v ⬝ᵥ ((c • σ) *ᵥ v)).re = c * (star v ⬝ᵥ (σ *ᵥ v)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

theorem purity_le_of_threshold {T : Type*} [Fintype T] [DecidableEq T] {N : Matrix T T ℂ}
    (hN : N.PosSemidef) (htr : N.trace.re ≤ 1) {l : ℝ} (hl : 0 ≤ l)
    (h : (l • (1 : Matrix T T ℂ) - N).PosSemidef) : (N * N).trace.re ≤ l := by
  calc (N * N).trace.re ≤ l * N.trace.re := purity_le hN l h
    _ ≤ l * 1 := mul_le_mul_of_nonneg_left htr hl
    _ = l := mul_one l

theorem threshold_mono {T : Type*} [Fintype T] [DecidableEq T] {N : Matrix T T ℂ} {a b : ℝ}
    (hab : a ≤ b) (h : (a • (1 : Matrix T T ℂ) - N).PosSemidef) :
    (b • (1 : Matrix T T ℂ) - N).PosSemidef := by
  have hsplit : b • (1 : Matrix T T ℂ) - N = (a • (1 : Matrix T T ℂ) - N) +
      (b - a) • (1 : Matrix T T ℂ) := by
    rw [sub_smul]
    abel
  rw [hsplit]
  exact h.add (Matrix.PosSemidef.smul Matrix.PosSemidef.one (sub_nonneg.2 hab))

theorem purity_pair_of_or {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) (l : ℝ) (hl : 0 ≤ l)
    (hyp : ((marginal cutAB σ * marginal cutAB σ).trace.re ≤ l ∧
        (marginal cutAC σ * marginal cutAC σ).trace.re ≤ l) ∨
      ((l • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - marginal cutAB σ).PosSemidef ∧
        (l • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - marginal cutAC σ).PosSemidef)) :
    (marginal cutAB σ * marginal cutAB σ).trace.re ≤ l ∧
      (marginal cutAC σ * marginal cutAC σ).trace.re ≤ l := by
  rcases hyp with hP | ⟨hL1, hL2⟩
  · exact hP
  · have hP1 : (marginal cutAB σ).PosSemidef := by
      rw [marginal_cutAB n σ]
      exact margOf_posSemidef (cutEquiv eAB n) hσ
    have hP2 : (marginal cutAC σ).PosSemidef := by
      rw [marginal_cutAC n σ]
      exact margOf_posSemidef (cutEquiv eAC n) hσ
    have hT1 : (marginal cutAB σ).trace.re ≤ 1 := by
      rw [marginal_cutAB n σ, trace_margOf (cutEquiv eAB n) σ]
      exact htr
    have hT2 : (marginal cutAC σ).trace.re ≤ 1 := by
      rw [marginal_cutAC n σ, trace_margOf (cutEquiv eAC n) σ]
      exact htr
    exact ⟨purity_le_of_threshold hP1 hT1 hl hL1, purity_le_of_threshold hP2 hT2 hl hL2⟩

theorem overlap_beta_relaxed {n : ℕ} {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (hyp : ((marginal cutAB σ * marginal cutAB σ).trace.re ≤ Real.exp (-(n * (rate - s))) ∧
        (marginal cutAC σ * marginal cutAC σ).trace.re ≤ Real.exp (-(n * (rate - s)))) ∨
      ((Real.exp (-(n * (rate - s))) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
          marginal cutAB σ).PosSemidef ∧
        (Real.exp (-(n * (rate - s))) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
          marginal cutAC σ).PosSemidef)) :
    (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).im = 0 ∧
      0 ≤ (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ∧
      (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤
        Real.exp (-(n * (2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi)) - s / 2))) := by
  obtain ⟨hAB, hAC⟩ := purity_pair_of_or hσ htr _ (Real.exp_pos _).le hyp
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hns : 0 ≤ (n : ℝ) * s := mul_nonneg hn hs
  have hc0 : 0 ≤ Real.exp (-((n : ℝ) * s) / 2) := (Real.exp_pos _).le
  have hc1 : Real.exp (-((n : ℝ) * s) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hcc : Real.exp (-((n : ℝ) * s) / 2) * Real.exp (-((n : ℝ) * s) / 2) *
      Real.exp (-(n * (rate - s))) = Real.exp (-(n * rate)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hτ : (Real.exp (-((n : ℝ) * s) / 2) • σ).PosSemidef := hσ.smul hc0
  have hτtr : (Real.exp (-((n : ℝ) * s) / 2) • σ).trace.re ≤ 1 := by
    rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    exact (mul_le_of_le_one_left (trace_real hσ).2 hc1).trans htr
  have hτAB : (marginal cutAB (Real.exp (-((n : ℝ) * s) / 2) • σ) *
      marginal cutAB (Real.exp (-((n : ℝ) * s) / 2) • σ)).trace.re ≤
        Real.exp (-(n * rate)) := by
    rw [marginal_real_smul, purity_real_smul, ← hcc]
    exact mul_le_mul_of_nonneg_left hAB (mul_nonneg hc0 hc0)
  have hτAC : (marginal cutAC (Real.exp (-((n : ℝ) * s) / 2) • σ) *
      marginal cutAC (Real.exp (-((n : ℝ) * s) / 2) • σ)).trace.re ≤
        Real.exp (-(n * rate)) := by
    rw [marginal_real_smul, purity_real_smul, ← hcc]
    exact mul_le_mul_of_nonneg_left hAC (mul_nonneg hc0 hc0)
  have hb := overlap_beta hτ hτtr hτAB hτAC
  rw [quad_real_smul] at hb
  obtain ⟨him, hre⟩ := quad_real hσ (statePow n)
  refine ⟨him, hre, ?_⟩
  have he : Real.exp ((n : ℝ) * s / 2) * Real.exp (-((n : ℝ) * s) / 2) = 1 := by
    rw [← Real.exp_add, show (n : ℝ) * s / 2 + -((n : ℝ) * s) / 2 = 0 by ring, Real.exp_zero]
  calc (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re =
        (Real.exp ((n : ℝ) * s / 2) * Real.exp (-((n : ℝ) * s) / 2)) *
          (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re := by rw [he, one_mul]
    _ = Real.exp ((n : ℝ) * s / 2) * (Real.exp (-((n : ℝ) * s) / 2) *
          (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re) := mul_assoc _ _ _
    _ ≤ Real.exp ((n : ℝ) * s / 2) *
          Real.exp (-(n * (2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi))))) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (-(n * (2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi)) - s / 2))) := by
        rw [← Real.exp_add]
        congr 1
        ring

theorem overlap_loss {l : ℝ} (hl : l < 1 / 1000 + 2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi))) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ),
      σ.PosSemidef → σ.trace.re ≤ 1 →
      (((marginal cutAB σ * marginal cutAB σ).trace.re ≤
            Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l))) ∧
          (marginal cutAC σ * marginal cutAC σ).trace.re ≤
            Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l)))) ∨
        ((Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l))) •
            (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - marginal cutAB σ).PosSemidef ∧
          (Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l))) •
            (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - marginal cutAC σ).PosSemidef)) →
      (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).im = 0 ∧
        0 ≤ (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ∧
        (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤ Real.exp (-(n * c)) := by
  refine ⟨2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi)) - max 0 (l - 1 / 1000) / 2, ?_, ?_⟩
  · have hb := beta_pos
    rcases le_total (l - 1 / 1000) 0 with h | h
    · rw [max_eq_left h]
      linarith
    · rw [max_eq_right h]
      linarith
  · intro n σ hσ htr hyp
    have hs : 0 ≤ max 0 (l - 1 / 1000) := le_max_left _ _
    have hle : Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l))) ≤
        Real.exp (-(n * (rate - max 0 (l - 1 / 1000)))) := by
      apply Real.exp_le_exp.2
      have hr : rate = Real.log 2 + Real.log 3 / 2 - 1 / 1000 := rfl
      have hm := le_max_right 0 (l - 1 / 1000)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hmul := mul_le_mul_of_nonneg_left
        (show Real.log 2 + Real.log 3 / 2 - 1 / 1000 - max 0 (l - 1 / 1000) ≤
          Real.log 2 + Real.log 3 / 2 - l by linarith) hn
      rw [hr]
      linarith
    apply overlap_beta_relaxed hσ htr hs
    rcases hyp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.trans hle, h2.trans hle⟩
    · exact Or.inr ⟨threshold_mono hle h1, threshold_mono hle h2⟩

theorem overlap_loss_wide {l : ℝ}
    (hl : l < 1 / 1000 + 2 * (2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi)))) :
    0 < 2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi)) - max 0 (l - 1 / 1000) / 2 ∧
      ∀ (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ),
      σ.PosSemidef → σ.trace.re ≤ 1 →
      (((marginal cutAB σ * marginal cutAB σ).trace.re ≤
            Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l))) ∧
          (marginal cutAC σ * marginal cutAC σ).trace.re ≤
            Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l)))) ∨
        ((Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l))) •
            (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - marginal cutAB σ).PosSemidef ∧
          (Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l))) •
            (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - marginal cutAC σ).PosSemidef)) →
      (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).im = 0 ∧
        0 ≤ (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ∧
        (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤
          Real.exp (-(n * (2 * (63 / 200000000 - 9 / (10 ^ 9 * Real.pi)) -
            max 0 (l - 1 / 1000) / 2))) := by
  refine ⟨?_, ?_⟩
  · have hb := beta_pos
    rcases le_total (l - 1 / 1000) 0 with h | h
    · rw [max_eq_left h]
      linarith
    · rw [max_eq_right h]
      linarith
  · intro n σ hσ htr hyp
    have hs : 0 ≤ max 0 (l - 1 / 1000) := le_max_left _ _
    have hle : Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - l))) ≤
        Real.exp (-(n * (rate - max 0 (l - 1 / 1000)))) := by
      apply Real.exp_le_exp.2
      have hr : rate = Real.log 2 + Real.log 3 / 2 - 1 / 1000 := rfl
      have hm := le_max_right 0 (l - 1 / 1000)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hmul := mul_le_mul_of_nonneg_left
        (show Real.log 2 + Real.log 3 / 2 - 1 / 1000 - max 0 (l - 1 / 1000) ≤
          Real.log 2 + Real.log 3 / 2 - l by linarith) hn
      rw [hr]
      linarith
    apply overlap_beta_relaxed hσ htr hs
    rcases hyp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.trans hle, h2.trans hle⟩
    · exact Or.inr ⟨threshold_mono hle h1, threshold_mono hle h2⟩

theorem thm_main_zero (σ : Matrix (Fin 0 → Word) (Fin 0 → Word) ℂ) (hσ : σ.PosSemidef)
    (htr : σ.trace.re ≤ 1) :
    (star (statePow 0) ⬝ᵥ (σ *ᵥ statePow 0)).im = 0 ∧
      0 ≤ (star (statePow 0) ⬝ᵥ (σ *ᵥ statePow 0)).re ∧
      (star (statePow 0) ⬝ᵥ (σ *ᵥ statePow 0)).re ≤ Real.exp (-((0 : ℕ) : ℝ) / 2000000) := by
  have he : star (statePow 0) ⬝ᵥ (σ *ᵥ statePow 0) = σ.trace := by
    simp [statePow, dotProduct, mulVec, Matrix.trace]
  obtain ⟨him, hre⟩ := quad_real hσ (statePow 0)
  refine ⟨him, hre, ?_⟩
  rw [he, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
  exact htr

end P0009
