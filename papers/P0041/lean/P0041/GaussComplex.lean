module

public import P0041.Uniform
public import P0041.Theorems
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

namespace P0041

open Module MeasureTheory B0120

theorem ncRank_comp_equiv {K X Y ι κ : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (e : ι ≃ κ) (f : κ → X →ₗ[K] Y) :
    ncRank (fun i => f (e i)) = ncRank f := by
  unfold ncRank
  congr 1
  funext U
  rw [show (⨆ i, U.map (f (e i))) = ⨆ k, U.map (f k) from
    Equiv.iSup_comp (g := fun k => U.map (f k)) e]

variable {F : Type} [Field F] [Fintype F]

theorem norm_sq_gaussSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ‖gaussSum χ ψ‖ ^ 2 = Fintype.card F := by
  have h1 : gaussSum χ ψ * star (gaussSum χ ψ) = Fintype.card F := by
    rw [star_gaussSum_eq]
    exact gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
  have h2 : ((‖gaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) = Fintype.card F := by
    rw [← h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h2

theorem norm_gaussSum_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : MulChar F ℂ) :
    ‖gaussSum χ ψ‖ ≤ Real.sqrt (Fintype.card F) := by
  by_cases hχ : χ = 1
  · rw [hχ, gaussSum_one_left hψ, norm_neg, norm_one]
    exact Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
  · rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_gaussSum hψ hχ]

theorem sum_mulChar_mul_star [DecidableEq F] [Fintype (MulChar F ℂ)] (x y : F) :
    ∑ t : MulChar F ℂ, t x * star (t y) =
      if x = y ∧ x ≠ 0 then (Fintype.card (MulChar F ℂ) : ℂ) else 0 := by
  have : NeZero ((Monoid.exponent Fˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  by_cases hx : x = 0
  · simp [hx, MulChar.map_zero]
  by_cases hy : y = 0
  · simp [hy, hx, MulChar.map_zero]
  have e : ∀ t : MulChar F ℂ, t x * star (t y) = t (x * y⁻¹) := fun t => by
    rw [MulChar.star_apply', MulChar.inv_apply', map_mul]
  simp only [e]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left ⟨rfl, hx⟩, mul_inv_cancel₀ hx]
    simp
  · rw [ite_eq_right fun h => hxy h.1]
    have ha : x * y⁻¹ ≠ 1 := fun h => hxy ((mul_inv_eq_one₀ hy).1 h)
    obtain ⟨t₀, ht₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F ℂ ha
    have hs : ∑ t : MulChar F ℂ, t (x * y⁻¹) =
        t₀ (x * y⁻¹) * ∑ t : MulChar F ℂ, t (x * y⁻¹) := by
      calc ∑ t : MulChar F ℂ, t (x * y⁻¹) = ∑ t : MulChar F ℂ, (t₀ * t) (x * y⁻¹) :=
            (Equiv.sum_comp (Equiv.mulLeft t₀) (fun t : MulChar F ℂ => t (x * y⁻¹))).symm
        _ = ∑ t : MulChar F ℂ, t₀ (x * y⁻¹) * t (x * y⁻¹) := by simp only [MulChar.mul_apply]
        _ = _ := by rw [Finset.mul_sum]
    have h0 : (1 - t₀ (x * y⁻¹)) * ∑ t : MulChar F ℂ, t (x * y⁻¹) = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.2 (Ne.symm ht₀))

theorem sum_norm_sq_gaussSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) [Fintype (MulChar F ℂ)] :
    ∑ u : MulChar F ℂ, ‖gaussSum u ψ‖ ^ 2 =
      (Fintype.card (MulChar F ℂ) : ℝ) * Fintype.card F + (1 - Fintype.card F) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), gaussSum_one_left hψ, norm_neg, norm_one,
    one_pow]
  have h : ∀ u ∈ Finset.univ.erase (1 : MulChar F ℂ), ‖gaussSum u ψ‖ ^ 2 =
      (Fintype.card F : ℝ) := fun u hu => norm_sq_gaussSum hψ (Finset.ne_of_mem_erase hu)
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 1),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_pred Fintype.card_pos]
  ring

theorem sum_gaussSum_mul_star_eq_zero [DecidableEq F] [Fintype (MulChar F ℂ)]
    {ψ : AddChar F ℂ} {γ γ' : MulChar F ℂ} (h : γ ≠ γ') :
    ∑ t : MulChar F ℂ, gaussSum (t * γ) ψ * star (gaussSum (t * γ') ψ) = 0 := by
  have hR : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  have hψψ : ∀ x, ψ x * star (ψ x) = 1 := fun x => by
    rw [← starRingEnd_apply, AddChar.starComp_apply hR, AddChar.inv_apply,
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hcx : ∀ x, γ x * ψ x * star (γ' x * ψ x) = (γ * γ'⁻¹) x := fun x => by
    rw [star_mul', MulChar.star_apply', MulChar.mul_apply]
    linear_combination (γ x * γ'⁻¹ x) * hψψ x
  have key : ∀ t : MulChar F ℂ, gaussSum (t * γ) ψ * star (gaussSum (t * γ') ψ) =
      ∑ x, ∑ y, γ x * ψ x * star (γ' y * ψ y) * (t x * star (t y)) := fun t => by
    simp only [gaussSum, star_sum, Finset.sum_mul_sum, MulChar.mul_apply, star_mul']
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hx : ∀ x, ∑ t : MulChar F ℂ, ∑ y, γ x * ψ x * star (γ' y * ψ y) * (t x * star (t y)) =
      (Fintype.card (MulChar F ℂ) : ℂ) * (γ * γ'⁻¹) x := fun x => by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_mulChar_mul_star]
    rw [Finset.sum_eq_single x
      (fun y _ hyx => by rw [ite_eq_right fun h' => hyx h'.1.symm, mul_zero])
      (fun hx' => absurd (Finset.mem_univ x) hx')]
    by_cases hx0 : x = 0
    · rw [hx0]
      simp [MulChar.map_zero]
    · rw [ite_eq_left ⟨rfl, hx0⟩, hcx x, mul_comm]
  rw [Finset.sum_congr rfl fun t _ => key t, Finset.sum_comm, Finset.sum_congr rfl fun x _ => hx x,
    ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one fun h' => h (mul_inv_eq_one.1 h'), mul_zero]

theorem ncRank_eq_zero_of_rank_eq_zero {k l ι : Type*} [Fintype k] [Fintype l]
    (M : ι → Matrix l k ℂ) (h : ∀ i, (M i).rank = 0) : ncRank (fun i => (M i).mulVecLin) = 0 := by
  have h1 := ncRank_le_finrank_iSup (fun i => (M i).mulVecLin)
  have h2 : (⨆ i, LinearMap.range (M i).mulVecLin) = ⊥ :=
    iSup_eq_bot.2 fun i => Submodule.finrank_eq_zero.1 (h i)
  rw [h2, finrank_bot] at h1
  omega

theorem cor_gauss_complex [DecidableEq F] [Fintype (MulChar F ℂ)] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (k l : ℕ) (M : MulChar F ℂ → Matrix (Fin l) (Fin k) ℂ) :
    ((Fintype.card F : ℝ) - 1) ^ 2 * (ncRank (fun γ => (M γ).mulVecLin) : ℝ) ^ 2 ≤
      Fintype.card F * (∑ γ, ((M γ).rank : ℝ)) *
        ∑ t : MulChar F ℂ, ((∑ γ, gaussSum (t * γ) ψ • M γ).rank : ℝ) := by
  have : NeZero ((Monoid.exponent Fˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have hcard : Fintype.card (MulChar F ℂ) = Fintype.card F - 1 := by
    have h := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units] at h
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hN : (Fintype.card (MulChar F ℂ) : ℝ) = Fintype.card F - 1 := by
    rw [hcard, Nat.cast_sub hq1.le, Nat.cast_one]
  have hQ : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hN0 : (0 : ℝ) < Fintype.card (MulChar F ℂ) := by exact_mod_cast Fintype.card_pos
  set s : ℝ := Real.sqrt (Fintype.card F)
  have hs : 0 < s := Real.sqrt_pos.2 hQ
  have hs2 : s ^ 2 = Fintype.card F := Real.sq_sqrt hQ.le
  have hsC : ((s : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')
  have hns : ‖((s : ℂ))⁻¹‖ = s⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  let : MeasurableSpace (MulChar F ℂ) := ⊤
  have : MeasurableSingletonClass (MulChar F ℂ) := ⟨fun _ => trivial⟩
  have := isProbabilityMeasure_uniform (MulChar F ℂ)
  set e := (Fintype.equivFin (MulChar F ℂ)).symm
  have hb : ∀ (i : Fin (Fintype.card (MulChar F ℂ))) (t : MulChar F ℂ),
      ‖(s : ℂ)⁻¹ * gaussSum (t * e i) ψ‖ ≤ 1 := fun i t => by
    rw [norm_mul, hns, inv_mul_le_iff₀ hs, mul_one]
    exact norm_gaussSum_le hψ _
  have hQ0 : (Fintype.card F : ℝ) ≠ 0 := hQ.ne'
  have hQ1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    rw [← hN]
    exact hN0.ne'
  have hη : ∀ i : Fin (Fintype.card (MulChar F ℂ)), 1 - 1 / (Fintype.card F : ℝ) ≤
      ∫ t, ‖(s : ℂ)⁻¹ * gaussSum (t * e i) ψ‖ ^ 2 ∂
        ((Fintype.card (MulChar F ℂ) : ENNReal)⁻¹ • Measure.count) := fun i => by
    rw [integral_uniform]
    have h1 : ∀ t : MulChar F ℂ, ‖(s : ℂ)⁻¹ * gaussSum (t * e i) ψ‖ ^ 2 =
        ‖gaussSum (t * e i) ψ‖ ^ 2 / Fintype.card F := fun t => by
      rw [norm_mul, hns, mul_pow, inv_pow, hs2, inv_mul_eq_div]
    simp only [h1]
    rw [← Finset.sum_div, Fintype.sum_equiv (Equiv.mulRight (e i))
      (fun t => ‖gaussSum (t * e i) ψ‖ ^ 2) (fun u => ‖gaussSum u ψ‖ ^ 2) (fun _ => rfl),
      sum_norm_sq_gaussSum hψ, hN, smul_eq_mul]
    apply le_of_eq
    field_simp
    ring
  have hμ : ∀ i j : Fin (Fintype.card (MulChar F ℂ)), i ≠ j →
      ‖∫ t, (s : ℂ)⁻¹ * gaussSum (t * e i) ψ * star ((s : ℂ)⁻¹ * gaussSum (t * e j) ψ) ∂
        ((Fintype.card (MulChar F ℂ) : ENNReal)⁻¹ • Measure.count)‖ ≤ 0 := fun i j hij => by
    rw [integral_uniform]
    have h1 : ∀ t : MulChar F ℂ, (s : ℂ)⁻¹ * gaussSum (t * e i) ψ *
        star ((s : ℂ)⁻¹ * gaussSum (t * e j) ψ) = ((s : ℂ)⁻¹ * star ((s : ℂ)⁻¹)) *
          (gaussSum (t * e i) ψ * star (gaussSum (t * e j) ψ)) := fun t => by
      rw [star_mul']
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, ← Finset.mul_sum,
      sum_gaussSum_mul_star_eq_zero (e.injective.ne hij), mul_zero, smul_zero, norm_zero]
  have h := R0286 k l (Fintype.card (MulChar F ℂ)) (fun i => M (e i)) (MulChar F ℂ)
    ((Fintype.card (MulChar F ℂ) : ENNReal)⁻¹ • Measure.count)
    (fun i t => (s : ℂ)⁻¹ * gaussSum (t * e i) ψ) (1 / Fintype.card F) 0 le_rfl
    (fun _ => measurable_from_top) hb hη hμ
  have hr : ∀ t : MulChar F ℂ,
      ((∑ i, ((s : ℂ)⁻¹ * gaussSum (t * e i) ψ) • M (e i)).rank : ℝ) =
        ((∑ γ, gaussSum (t * γ) ψ • M γ).rank : ℝ) := fun t => by
    rw [Equiv.sum_comp e (fun γ => ((s : ℂ)⁻¹ * gaussSum (t * γ) ψ) • M γ)]
    simp only [← smul_smul, ← Finset.smul_sum]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hsC)]
  rw [ncRank_comp_equiv e (fun γ => (M γ).mulVecLin),
    Equiv.sum_comp e (fun γ => ((M γ).rank : ℝ)), integral_uniform] at h
  simp only [hr, zero_mul, sub_zero, smul_eq_mul] at h
  have hS0 : (0 : ℝ) ≤ ∑ γ, ((M γ).rank : ℝ) := Finset.sum_nonneg fun γ _ => Nat.cast_nonneg _
  rcases eq_or_lt_of_le hS0 with hS | hS
  · have hr0 : ∀ γ, (M γ).rank = 0 := fun γ => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun γ _ =>
        (Nat.cast_nonneg ((M γ).rank) : (0 : ℝ) ≤ _)).1 hS.symm γ (Finset.mem_univ γ)
      exact_mod_cast this
    rw [ncRank_eq_zero_of_rank_eq_zero M hr0, ← hS]
    simp
  · have key := mul_le_mul_of_nonneg_right h (mul_pos (mul_pos hN0 hQ) hS).le
    have hSne : (∑ γ, ((M γ).rank : ℝ)) ≠ 0 := hS.ne'
    have e1 : (1 - 1 / (Fintype.card F : ℝ)) * (ncRank (fun γ => (M γ).mulVecLin) : ℝ) ^ 2 /
        (∑ γ, ((M γ).rank : ℝ)) * ((Fintype.card (MulChar F ℂ) : ℝ) * Fintype.card F *
          ∑ γ, ((M γ).rank : ℝ)) =
        ((Fintype.card F : ℝ) - 1) ^ 2 * (ncRank (fun γ => (M γ).mulVecLin) : ℝ) ^ 2 := by
      rw [hN]
      field_simp
    have e2 : ((Fintype.card (MulChar F ℂ) : ℝ))⁻¹ *
        (∑ t : MulChar F ℂ, ((∑ γ, gaussSum (t * γ) ψ • M γ).rank : ℝ)) *
          ((Fintype.card (MulChar F ℂ) : ℝ) * Fintype.card F * ∑ γ, ((M γ).rank : ℝ)) =
        Fintype.card F * (∑ γ, ((M γ).rank : ℝ)) *
          ∑ t : MulChar F ℂ, ((∑ γ, gaussSum (t * γ) ψ • M γ).rank : ℝ) := by
      field_simp
    rw [e1, e2] at key
    exact key

theorem card_mulChar_complex [Fintype (MulChar F ℂ)] :
    Fintype.card (MulChar F ℂ) = Fintype.card F - 1 := by
  classical
  have : NeZero ((Monoid.exponent Fˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have h := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units] at h

theorem cor_gauss_complex_of_gauss [Fintype (MulChar F ℂ)] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (k l : ℕ) (M : MulChar F ℂ → Matrix (Fin l) (Fin k) ℂ) :
    ((Fintype.card F : ℝ) - 1) ^ 2 * (ncRank (fun γ => (M γ).mulVecLin) : ℝ) ^ 2 ≤
      Fintype.card F * (∑ γ, ((M γ).rank : ℝ)) *
        ∑ t : MulChar F ℂ, ((∑ γ, gaussSum (t * γ) ψ • M γ).rank : ℝ) := by
  have h := thm_gauss F ℂ (Fin k → ℂ) (Fin l → ℂ) ψ hψ card_mulChar_complex
    (fun γ => (M γ).mulVecLin)
  have e : ∀ t : MulChar F ℂ, ∑ γ, gaussSum (t * γ) ψ • (M γ).mulVecLin =
      (∑ γ, gaussSum (t * γ) ψ • M γ).mulVecLin := fun t => by
    rw [← Matrix.toLin'_apply', map_sum]
    simp only [map_smul, Matrix.toLin'_apply']
  have e' : ∀ t : MulChar F ℂ, ((∑ γ, gaussSum (t * γ) ψ • M γ).rank : ℝ) =
      (finrank ℂ ↥(LinearMap.range (∑ γ, gaussSum (t * γ) ψ • (M γ).mulVecLin)) : ℝ) :=
    fun t => by rw [e t, Matrix.rank]
  rw [Finset.sum_congr rfl fun t _ => e' t]
  exact h

end P0041
