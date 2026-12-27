module

public import P0039.Theorems

@[expose] public section

namespace P0039

open B0118 Finset Matrix
open scoped ComplexOrder

noncomputable section

theorem cor_fixed_dimension (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) (w : Matrix (Fin n) (Fin n) ℝ)
    (hw : IsWeight w) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Matrix (Fin n) (Fin n) ℝ, IsWeight w' ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      (supportSize w' : ℝ) ≤ 126187200 ^ 2 * p ^ 2 * n / ε ^ 2 ∧
      (quantumCutHamiltonian p w' - ((1 - ε : ℝ) : ℂ) • quantumCutHamiltonian p w).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • quantumCutHamiltonian p w - quantumCutHamiltonian p w').PosSemidef := by
  obtain ⟨w', h1, h2, h3, h4⟩ := thm_sparsifier n p hn hp w hw ε hε0 hε1
  exact ⟨w', h1, h2, h3, h4 p hp le_rfl⟩

theorem cor_qubit (n : ℕ) (hn : 2 ≤ n) (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Matrix (Fin n) (Fin n) ℝ, IsWeight w' ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      (supportSize w' : ℝ) ≤ 4 * 126187200 ^ 2 * n / ε ^ 2 ∧
      (quantumCutHamiltonian 2 w' - ((1 - ε : ℝ) : ℂ) • quantumCutHamiltonian 2 w).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • quantumCutHamiltonian 2 w - quantumCutHamiltonian 2 w').PosSemidef := by
  obtain ⟨w', h1, h2, h3, h4⟩ := cor_fixed_dimension n 2 hn le_rfl w hw ε hε0 hε1
  refine ⟨w', h1, h2, ?_, h4⟩
  have e : (126187200 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ 2 * n / ε ^ 2 = 4 * 126187200 ^ 2 * n / ε ^ 2 := by
    push_cast
    ring
  rw [← e]
  exact h3

theorem cor_partial_colouring {n : ℕ} (hn : 0 < n) {E : Type} [Fintype E] [DecidableEq E]
    (a : E → Fin n → ℝ) (hframe : ∀ v, ∑ e, (a e ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v)
    (hm : 48 ≤ Fintype.card E) :
    ∃ x : E → ℝ, (∀ e, |x e| ≤ 1) ∧
      3 * Fintype.card E ≤ 4 * (univ.filter fun e => |x e| = 1).card ∧
      ∀ v, |∑ e, x e * (a e ⬝ᵥ v) ^ 2| ≤
        1026 * Real.sqrt n / Real.sqrt (Fintype.card E) * (v ⬝ᵥ v) :=
  exists_partial_colouring hn hframe hm

theorem two_mul_supportSize_le {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    2 * supportSize w ≤ n * n - n := by
  have h1 : supportSize w ≤ (univ.filter fun e : Fin n × Fin n => e.1 < e.2).card := by
    rw [supportSize_eq]
    refine Finset.card_le_card fun e he => ?_
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, he.2.1⟩
  have h2 : (univ.filter fun e : Fin n × Fin n => e.1 < e.2).card =
      (univ.filter fun e : Fin n × Fin n => e.2 < e.1).card := by
    refine Finset.card_nbij' Prod.swap Prod.swap (fun e he => ?_) (fun e he => ?_)
      (fun e _ => Prod.swap_swap e) (fun e _ => Prod.swap_swap e)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at he ⊢
      exact he
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at he ⊢
      exact he
  have hdisj : Disjoint (univ.filter fun e : Fin n × Fin n => e.1 < e.2)
      (univ.filter fun e : Fin n × Fin n => e.2 < e.1) :=
    Finset.disjoint_filter.2 fun e _ h h' => lt_asymm h h'
  have hsub : (univ.filter fun e : Fin n × Fin n => e.1 < e.2) ∪
      (univ.filter fun e : Fin n × Fin n => e.2 < e.1) ⊆ (univ : Finset (Fin n)).offDiag := by
    intro e he
    rw [Finset.mem_union] at he
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    rcases he with h | h
    · exact (Finset.mem_filter.1 h).2.ne
    · exact (Finset.mem_filter.1 h).2.ne'
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin] at h3
  omega

theorem cor_small_support (n P : ℕ) (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w) (ε : ℝ)
    (hε0 : 0 < ε) (hsmall : (n : ℝ) - 1 ≤ 2 * 126187200 ^ 2 * P ^ 2 / ε ^ 2) :
    IsWeight w ∧ (∀ i j, w i j = 0 → w i j = 0) ∧
      (supportSize w : ℝ) ≤ 126187200 ^ 2 * P ^ 2 * n / ε ^ 2 ∧
      ∀ p : ℕ, 2 ≤ p → p ≤ P →
        (quantumCutHamiltonian p w - ((1 - ε : ℝ) : ℂ) • quantumCutHamiltonian p w).PosSemidef ∧
        (((1 + ε : ℝ) : ℂ) • quantumCutHamiltonian p w - quantumCutHamiltonian p w).PosSemidef := by
  refine ⟨hw, fun _ _ h => h, ?_, fun p _ _ => ?_⟩
  · have hε2 : 0 < ε ^ 2 := by positivity
    have hN := two_mul_supportSize_le w
    have hR : ((2 * supportSize w : ℕ) : ℝ) ≤ ((n * n - n : ℕ) : ℝ) := by exact_mod_cast hN
    rw [Nat.cast_sub (Nat.le_mul_self n)] at hR
    push_cast at hR
    rw [le_div_iff₀ hε2]
    rw [le_div_iff₀ hε2] at hsmall
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_right hR hε2.le, mul_le_mul_of_nonneg_left hsmall hn0]
  · have hH : (quantumCutHamiltonian p w).PosSemidef := by
      refine posSemidef_quantumCutHamiltonian w fun ψ => ?_
      unfold interchangeEnergy
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact mul_nonneg (hw.2.2 i j) (swapEnergy_nonneg ψ i j)
      · exact le_rfl
    have hε : (0 : ℂ) ≤ ((ε : ℝ) : ℂ) := Complex.zero_le_real.mpr hε0.le
    have e1 : quantumCutHamiltonian p w - ((1 - ε : ℝ) : ℂ) • quantumCutHamiltonian p w =
        ((ε : ℝ) : ℂ) • quantumCutHamiltonian p w := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_sub_cancel]
    have e2 : ((1 + ε : ℝ) : ℂ) • quantumCutHamiltonian p w - quantumCutHamiltonian p w =
        ((ε : ℝ) : ℂ) • quantumCutHamiltonian p w := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, add_sub_cancel_left]
    rw [e1, e2]
    exact ⟨hH.smul hε, hH.smul hε⟩

theorem cor_partial_colouring_strict {n : ℕ} (hn : 0 < n) {E : Type} [Fintype E] [DecidableEq E]
    (a : E → Fin n → ℝ) (hframe : ∀ v, ∑ e, (a e ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v)
    (hm : 48 ≤ Fintype.card E) :
    ∃ x : E → ℝ, (∀ e, |x e| ≤ 1) ∧
      3 * Fintype.card E < 4 * (univ.filter fun e => |x e| = 1).card ∧
      ∀ v, |∑ e, x e * (a e ⬝ᵥ v) ^ 2| ≤
        1026 * Real.sqrt n / Real.sqrt (Fintype.card E) * (v ⬝ᵥ v) := by
  have hm0 : (0 : ℝ) < Fintype.card E := by
    have : 0 < Fintype.card E := by omega
    exact_mod_cast this
  set η := Real.sqrt (Fintype.card E)
  have hη : 0 < η := Real.sqrt_pos.2 hm0
  have hη2 : η ^ 2 = Fintype.card E := Real.sq_sqrt hm0.le
  set κ := 1024 * Real.sqrt n / Fintype.card E with hκdef
  have hκ : 1024 * η ^ 2 * Real.sqrt n ≤ κ * (Fintype.card E : ℝ) ^ 2 := by
    rw [hη2, hκdef, sq, ← mul_assoc, div_mul_cancel₀ _ hm0.ne']
    apply le_of_eq
    ring
  have hB0 : BarrierBound η (frameOperator a 0)
      (2 * Real.sqrt n + κ * ∑ e, (0 : E → ℝ) e ^ 2) := by
    rw [frameOperator_zero]
    simpa using barrierBound_zero hn η
  have hB0' : BarrierBound η (frameOperator a (-0))
      (2 * Real.sqrt n + κ * ∑ e, (0 : E → ℝ) e ^ 2) := by
    rw [neg_zero]
    exact hB0
  obtain ⟨x, hx, hB, hB', hend⟩ := exists_walk_end hn hη hframe hm hκ (Fintype.card E)
    (Nat.ceil ((Fintype.card E : ℝ) / (1 / (2 * η)) ^ 2) + 1) 0 (Finset.card_le_univ _)
    (lt_add_ceil_mul _ _ _ (Finset.sum_nonneg fun e _ => sq_nonneg _) (by positivity))
    (fun e => by simp) hB0 hB0'
  refine ⟨x, hx, ?_, fun v => ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := univ) (fun e => |x e| = 1)
    have hfr : univ.filter (fun e => ¬|x e| = 1) = fractionalSet x := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_fractionalSet]
      exact ⟨fun h => lt_of_le_of_ne (hx e) h, fun h => h.ne⟩
    rw [hfr, Finset.card_univ] at hsplit
    omega
  · have hκ0 : 0 ≤ κ := by
      rw [hκdef]
      positivity
    have hV : 2 * Real.sqrt n + κ * ∑ e, x e ^ 2 ≤ 1026 * Real.sqrt n := by
      have h1 : κ * ∑ e, x e ^ 2 ≤ κ * Fintype.card E :=
        mul_le_mul_of_nonneg_left (sum_sq_le_card hx) hκ0
      have h2 : κ * Fintype.card E = 1024 * Real.sqrt n := by
        rw [hκdef, div_mul_cancel₀ _ hm0.ne']
      linarith
    have h1 := barrierBound_quadratic (barrierBound_mono hB hV) v
    have h2 := barrierBound_quadratic (barrierBound_mono hB' hV) v
    rw [dotProduct_frameOperator_mulVec] at h1 h2
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg] at h2
    have e : 1026 * Real.sqrt n / η * (v ⬝ᵥ v) = 1026 * Real.sqrt n * (v ⬝ᵥ v) / η := by ring
    have hu : ∑ e, x e * (a e ⬝ᵥ v) ^ 2 ≤ 1026 * Real.sqrt n * (v ⬝ᵥ v) / η := by
      rw [le_div_iff₀ hη]
      linarith
    have hl : -∑ e, x e * (a e ⬝ᵥ v) ^ 2 ≤ 1026 * Real.sqrt n * (v ⬝ᵥ v) / η := by
      rw [le_div_iff₀ hη]
      linarith
    rw [e, abs_le]
    exact ⟨by linarith, hu⟩

end

end P0039
