module

public import B0048

public section

namespace P0009Conditional

open B0048 B0031.Statements B0048.Statements Matrix
open scoped ComplexOrder

theorem thm_cond : B0048.Statements.NoConditionalSmoothing := B0048.R0106

theorem lem_cinv :
    (∀ (b : Fin 2) (w : Word), state (flipWord b w) = state w) ∧
    (∀ (b : Fin 2) (w : Word), chi b (parityWord w) * state w = state w) ∧
    (∀ (n : ℕ) (s : Fin n → Fin 2) (x : Fin n → Word),
      statePow n (flipEach flipWord s x) = statePow n x) ∧
    (∀ (n : ℕ) (t : Fin n → Fin 2) (x : Fin n → Word),
      phase parityWord t x * statePow n x = statePow n x) :=
  ⟨state_flipWord, chi_parityWord_mul_state, fun _ s x => statePow_flipEach s x,
    fun _ t x => phase_mul_statePow t x⟩

theorem lem_cpauli {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (f : Fin 2 → α → α)
    (p : α → Fin 2) (s t : Fin n → Fin 2) :
    (∀ M : Matrix (Fin n → α) (Fin n → α) ℂ, M.PosSemidef → (pauliConj f p s t M).PosSemidef) ∧
    (∀ M N : Matrix (Fin n → α) (Fin n → α) ℂ,
      pauliConj f p s t (M - N) = pauliConj f p s t M - pauliConj f p s t N) ∧
    (∀ (c : ℝ) (M : Matrix (Fin n → α) (Fin n → α) ℂ),
      pauliConj f p s t (c • M) = c • pauliConj f p s t M) ∧
    (∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ,
      (pauliConj flipWord parityWord s t σ).trace = σ.trace) ∧
    (∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ,
      overlap (pauliConj flipWord parityWord s t σ) = overlap σ) :=
  ⟨fun _ hM => pauliConj_posSemidef f p s t hM, pauliConj_sub f p s t, pauliConj_smul f p s t,
    trace_pauliConj s t, overlap_pauliConj s t⟩

theorem lem_cmarg {n : ℕ} (s t : Fin n → Fin 2) :
    (∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ,
      marginal cutAB (pauliConj flipWord parityWord s t σ) =
        pauliConj flipPair parityPair s t (marginal cutAB σ)) ∧
    (∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ,
      marginal cutAC (pauliConj flipWord parityWord s t σ) =
        pauliConj flipPair parityPair s t (marginal cutAC σ)) ∧
    (∀ τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      pauliConj flipPair parityPair s t (tensorOne τ) = tensorOne (pauliConj flipBit id s t τ)) :=
  ⟨marginal_cutAB_pauliConj s t, marginal_cutAC_pauliConj s t, pauliConj_tensorOne s t⟩

theorem lem_caverage {n : ℕ} {ι : Type*} :
    (∀ τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, τ.trace = (τ.trace.re : ℂ) →
      ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, pauliConj flipBit id s t τ =
        ((2 : ℝ) ^ n * τ.trace.re) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) ∧
    tensorOne (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 1 ∧
    (∀ (c : ℝ) (τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
      tensorOne (c • τ) = c • tensorOne τ) ∧
    (∀ (S : Finset ι) (f : ι → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
      tensorOne (∑ i ∈ S, f i) = ∑ i ∈ S, tensorOne (f i)) ∧
    (∀ (e : Pair → Pair → Word) (c : ℝ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ),
      marginal e (c • σ) = c • marginal e σ) ∧
    (∀ (e : Pair → Pair → Word) (S : Finset ι) (f : ι → Matrix (Fin n → Word) (Fin n → Word) ℂ),
      marginal e (∑ i ∈ S, f i) = ∑ i ∈ S, marginal e (f i)) :=
  ⟨sum_pauliConj, tensorOne_one, tensorOne_smul, tensorOne_sum, marginal_smul,
    fun e => marginal_sum e⟩

theorem lem_ctwirl {n : ℕ} (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    (σ.PosSemidef → (twirl σ).PosSemidef) ∧ (twirl σ).trace = σ.trace ∧
      overlap (twirl σ) = overlap σ :=
  ⟨twirl_posSemidef, trace_twirl σ, overlap_twirl σ⟩

theorem lem_crate (n : ℕ) :
    Real.exp (-(n * rate)) = Real.exp (-(n * conditionalRate)) / 2 ^ n :=
  exp_rate_eq

theorem lem_cbound {n : ℕ} {e : Pair → Pair → Word}
    {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ}
    (he : ∀ s t : Fin n → Fin 2, marginal e (pauliConj flipWord parityWord s t σ) =
      pauliConj flipPair parityPair s t (marginal e σ))
    {τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hτ : τ.PosSemidef) (htr : τ.trace.re ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (h : (c • tensorOne τ - marginal e σ).PosSemidef) :
    ((c / 2 ^ n) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      marginal e (twirl σ)).PosSemidef :=
  marginal_twirl_le he hτ htr hc h

theorem cor_condop (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hAB : (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      marginal cutAB σ).PosSemidef)
    (hAC : (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      marginal cutAC σ).PosSemidef) :
    (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).im = 0 ∧
      0 ≤ (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ∧
      (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤ Real.exp (-(n : ℝ) / 2000000) := by
  have hτ : (((2 : ℝ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.smul Matrix.PosSemidef.one (inv_nonneg.mpr (pow_nonneg zero_le_two n))
  have htrace : (((2 : ℝ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Complex.real_smul, Nat.cast_pow, Nat.cast_ofNat, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)
  have htrτ : (((2 : ℝ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).trace.re ≤ 1 := by
    rw [htrace, Complex.one_re]
  have hop : Real.exp (-(n * conditionalRate)) •
      tensorOne (((2 : ℝ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) =
      Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) := by
    rw [tensorOne_smul, tensorOne_one, smul_smul, exp_rate_eq, div_eq_mul_inv]
  exact B0048.R0106 n σ _ _ hσ htr hτ htrτ hτ htrτ (by rw [hop]; exact hAB)
    (by rw [hop]; exact hAC)

theorem cor_condtrace (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ)
    (Y Y' : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hY : Y.PosSemidef) (hYtr : Y.trace.re ≤ Real.exp (-(n * conditionalRate)))
    (hY' : Y'.PosSemidef) (hY'tr : Y'.trace.re ≤ Real.exp (-(n * conditionalRate)))
    (hAB : (tensorOne Y - marginal cutAB σ).PosSemidef)
    (hAC : (tensorOne Y' - marginal cutAC σ).PosSemidef) :
    (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).im = 0 ∧
      0 ≤ (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ∧
      (star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)).re ≤ Real.exp (-(n : ℝ) / 2000000) := by
  have hpos : ∀ Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, Z.PosSemidef →
      (Real.exp (n * conditionalRate) • Z).PosSemidef := fun Z hZ =>
    hZ.smul (Real.exp_pos _).le
  have htrZ : ∀ Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      Z.trace.re ≤ Real.exp (-(n * conditionalRate)) →
      (Real.exp (n * conditionalRate) • Z).trace.re ≤ 1 := fun Z hZ => by
    rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    calc Real.exp (n * conditionalRate) * Z.trace.re
        ≤ Real.exp (n * conditionalRate) * Real.exp (-(n * conditionalRate)) :=
          mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hop : ∀ Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      Real.exp (-(n * conditionalRate)) • tensorOne (Real.exp (n * conditionalRate) • Z) =
        tensorOne Z := fun Z => by
    rw [tensorOne_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  exact B0048.R0106 n σ _ _ hσ htr (hpos Y hY) (htrZ Y hYtr) (hpos Y' hY') (htrZ Y' hY'tr)
    (by rw [hop]; exact hAB) (by rw [hop]; exact hAC)

end P0009Conditional
