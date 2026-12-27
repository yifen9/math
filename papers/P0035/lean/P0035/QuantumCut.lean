module

public import P0035.Theorems

@[expose] public section

namespace P0035

open Finset Matrix B0088
open scoped ComplexOrder

theorem cor_quantum_cut_factorial (n : ℕ) (hn : 2 ≤ n) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (n.factorial : ℝ) / ε ^ 2 ∧
      ∀ d : ℕ,
        (quantumCutHamiltonian n d w' - (1 - ε) • quantumCutHamiltonian n d w).PosSemidef ∧
        ((1 + ε) • quantumCutHamiltonian n d w - quantumCutHamiltonian n d w').PosSemidef := by
  classical
  set P : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2 with hP
  set e : Fin P.card ≃ P := P.equivFin.symm
  have hN : 1 < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact lt_of_lt_of_le (by omega) (Nat.self_le_factorial n)
  obtain ⟨u, hu0, hus, huc, hud⟩ := exists_sparsifier hN hε0 hε1
    (fun l => Equiv.swap (e l).1.1 (e l).1.2) (fun l => w (e l).1.1 (e l).1.2) (fun l => hw _ _)
  set w' : Fin n → Fin n → ℝ := fun i j =>
    if h : (i, j) ∈ P then u (e.symm ⟨(i, j), h⟩) else 0 with hw'
  have hw'P : ∀ p (hp : p ∈ P), w' p.1 p.2 = u (e.symm ⟨p, hp⟩) := fun p hp => by
    simp only [hw']
    simp [hp]
  have hw'e : ∀ l, w' (e l).1.1 (e l).1.2 = u l := fun l => by
    rw [hw'P _ (e l).2]
    simp
  have hre : ∀ f : Fin n × Fin n → ℝ, ∑ p ∈ P, f p = ∑ l, f (e l).1 :=
    sum_finset_eq_sum_equivFin P
  refine ⟨w', fun i j => ?_, fun i j hij => ?_, ?_, fun dd => ?_⟩
  · simp only [hw']
    split_ifs
    exacts [hu0 _, le_rfl]
  · simp only [hw']
    split_ifs with h
    · apply hus
      simp [hij]
    · rfl
  · have hsub : (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0) ⊆
        (univ.filter fun l => u l ≠ 0).image (fun l => (e l).1) := by
      intro p hp
      obtain ⟨hlt, hne⟩ := (mem_filter.mp hp).2
      have hpP : p ∈ P := mem_filter.mpr ⟨mem_univ _, hlt⟩
      refine mem_image.mpr ⟨e.symm ⟨p, hpP⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rwa [← hw'P p hpP]
    have hc : ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w' p.1 p.2 ≠ 0).card : ℝ) ≤
        ((univ.filter fun l => u l ≠ 0).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    refine hc.trans (huc.trans (le_of_eq ?_))
    rw [Fintype.card_perm, Fintype.card_fin]
  · have hform : ∀ (c : ℝ) (v : (Fin n → Fin dd) → ℂ),
        star v ⬝ᵥ ((quantumCutHamiltonian n dd w' - c • quantumCutHamiltonian n dd w) *ᵥ v) =
          ((2⁻¹ * (∑ l, u l * ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) -
            c * (2⁻¹ * ∑ l, w (e l).1.1 (e l).1.2 *
              ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) : ℝ) : ℂ) := by
      intro c v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        quadratic_quantumCutHamiltonian, quadratic_quantumCutHamiltonian, ← hP, hre, hre,
        Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj]
      simp only [hw'e, mul_left_comm _ (2⁻¹ : ℝ), ← mul_sum]
    have hform' : ∀ (c : ℝ) (v : (Fin n → Fin dd) → ℂ),
        star v ⬝ᵥ ((c • quantumCutHamiltonian n dd w - quantumCutHamiltonian n dd w') *ᵥ v) =
          ((c * (2⁻¹ * ∑ l, w (e l).1.1 (e l).1.2 *
              ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) -
            2⁻¹ * (∑ l, u l * ∑ x, ‖v (x ∘ ⇑(Equiv.swap (e l).1.1 (e l).1.2)) - v x‖ ^ 2) :
              ℝ) : ℂ) := by
      intro c v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        quadratic_quantumCutHamiltonian, quadratic_quantumCutHamiltonian, ← hP, hre, hre,
        Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj]
      simp only [hw'e, mul_left_comm _ (2⁻¹ : ℝ), ← mul_sum]
    have hH := isHermitian_quantumCutHamiltonian n dd
    constructor
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        ((hH w').sub ((hH w).smul (star_trivial (1 - ε)))) fun v => ?_
      rw [hform, Complex.zero_le_real]
      have := (hud _ (isNegativeType_permutation v)).1
      beta_reduce at this
      linarith
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        (((hH w).smul (star_trivial (1 + ε))).sub (hH w')) fun v => ?_
      rw [hform', Complex.zero_le_real]
      have := (hud _ (isNegativeType_permutation v)).2
      beta_reduce at this
      linarith

def singletAmplitude (a b : Fin 2) : ℂ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

def singletTerm (n : ℕ) (i j : Fin n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => if ∀ l, l ≠ i → l ≠ j → x l = y l then
    singletAmplitude (x i) (x j) * star (singletAmplitude (y i) (y j)) else 0

theorem singletAmplitude_mul (a b c d : Fin 2) :
    singletAmplitude a b * star (singletAmplitude c d) =
      (if a = c ∧ b = d then 1 else 0) - (if c = b ∧ d = a then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [singletAmplitude]

theorem singletTerm_eq {n : ℕ} (i j : Fin n) :
    singletTerm n i j = 1 - swapOperator n 2 i j := by
  ext x y
  have hxy : x = y ↔ (∀ l, l ≠ i → l ≠ j → x l = y l) ∧ x i = y i ∧ x j = y j := by
    constructor
    · intro h
      subst h
      exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
    · rintro ⟨hA, hi, hj⟩
      funext l
      by_cases hl : l = i
      · rw [hl]
        exact hi
      · by_cases hl' : l = j
        · rw [hl']
          exact hj
        · exact hA l hl hl'
  have hsw : y = x ∘ Equiv.swap i j ↔
      (∀ l, l ≠ i → l ≠ j → x l = y l) ∧ y i = x j ∧ y j = x i := by
    constructor
    · intro h
      subst h
      refine ⟨fun l hl hl' => ?_, ?_, ?_⟩
      · simp [Equiv.swap_apply_of_ne_of_ne hl hl']
      · simp
      · simp
    · rintro ⟨hA, hi, hj⟩
      funext l
      by_cases hl : l = i
      · rw [hl, hi]
        simp
      · by_cases hl' : l = j
        · rw [hl', hj]
          simp
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hl hl']
          exact (hA l hl hl').symm
  simp only [singletTerm, of_apply, Matrix.sub_apply, Matrix.one_apply, swapOperator]
  by_cases hA : ∀ l, l ≠ i → l ≠ j → x l = y l
  · rw [ite_eq_left hA, singletAmplitude_mul]
    have e1 : (x i = y i ∧ x j = y j) ↔ x = y := by
      rw [hxy]
      exact ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩
    have e2 : (y i = x j ∧ y j = x i) ↔ y = x ∘ Equiv.swap i j := by
      rw [hsw]
      exact ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩
    rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  · simp only [ite_eq_right hA, ite_eq_right (fun h => hA (hxy.mp h).1),
      ite_eq_right (fun h => hA (hsw.mp h).1), sub_zero]

end P0035
