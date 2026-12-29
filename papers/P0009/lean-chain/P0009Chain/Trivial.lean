module

public import P0009Chain.Theorems
import Mathlib.Tactic.Abel

@[expose] public section

namespace P0009Chain

open Matrix B0085 B0085.Statements B0031.Statements
open scoped ComplexOrder Kronecker

section Levels

variable (n : ℕ) (t : ℝ)

noncomputable def keptWeightAt (J : Fin n → Fin 2) : ℝ :=
  if zeroCount J ≤ n * (1 / 2 + t) then levelWeights J else 0

noncomputable def removedWeightAt : ℝ :=
  ∑ J : Fin n → Fin 2, (if zeroCount J ≤ n * (1 / 2 + t) then 0 else (1 / 2 : ℝ) ^ n)

noncomputable def typicalPartAt : Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  ∑ J : Fin n → Fin 2, (keptWeightAt n t J : ℂ) • levelProjection J

noncomputable def eigenvalueBoundAt : ℝ :=
  Real.exp (-(n * Real.log 6) + Real.log 3 * (n * (1 / 2 + t)))

noncomputable def keptFactorAt : Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  ∑ J : Fin n → Fin 2,
    ((if zeroCount J ≤ n * (1 / 2 + t) then Real.sqrt (levelWeights J) else 0 : ℝ) : ℂ) •
      levelProjection J

theorem keptWeightAt_nonneg (J : Fin n → Fin 2) : 0 ≤ keptWeightAt n t J := by
  unfold keptWeightAt
  split_ifs
  · exact levelWeights_nonneg J
  · exact le_rfl

theorem removedWeightAt_nonneg : 0 ≤ removedWeightAt n t :=
  Finset.sum_nonneg fun J _ => by split_ifs <;> positivity

theorem removedWeightAt_le (ht : 0 ≤ t) :
    removedWeightAt n t ≤ Real.exp (-(2 * t ^ 2 * n)) := by
  unfold removedWeightAt
  exact sum_removed_le ht

theorem posSemidef_typicalPartAt : (typicalPartAt n t).PosSemidef :=
  posSemidef_sum_smul _ posSemidef_levelProjection _ (keptWeightAt_nonneg n t)

theorem trace_typicalPartAt :
    (typicalPartAt n t).trace = ((1 - removedWeightAt n t : ℝ) : ℂ) := by
  have h : ∀ J : Fin n → Fin 2, (keptWeightAt n t J : ℂ) * (levelProjection J).trace =
      ((if zeroCount J ≤ n * (1 / 2 + t) then (1 / 2 : ℝ) ^ n else 0 : ℝ) : ℂ) := by
    intro J
    unfold keptWeightAt
    split_ifs
    · rw [levelWeights_mul_trace]
      norm_num
    · simp
  have h2 : ∑ J : Fin n → Fin 2,
      (if zeroCount J ≤ n * (1 / 2 + t) then (1 / 2 : ℝ) ^ n else 0) =
        1 - removedWeightAt n t := by
    rw [removedWeightAt, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun J _ => ?_).trans sum_half_pow
    split_ifs <;> ring
  rw [typicalPartAt, trace_sum]
  simp only [trace_smul, smul_eq_mul, h]
  rw [← Complex.ofReal_sum, h2]

theorem eigenvalueBoundAt_eq :
    eigenvalueBoundAt n t = Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - t * Real.log 3))) := by
  rw [eigenvalueBoundAt, show (6 : ℝ) = 2 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  congr 1
  ring

theorem levelWeights_le_boundAt {J : Fin n → Fin 2} (h : zeroCount J ≤ n * (1 / 2 + t)) :
    levelWeights J ≤ eigenvalueBoundAt n t := by
  rw [levelWeights_eq_exp, eigenvalueBoundAt]
  apply Real.exp_le_exp.mpr
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  nlinarith

theorem posSemidef_boundAt_sub_typicalPartAt :
    ((eigenvalueBoundAt n t : ℂ) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      typicalPartAt n t).PosSemidef := by
  have e : (eigenvalueBoundAt n t : ℂ) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
      typicalPartAt n t = ∑ J : Fin n → Fin 2,
        ((eigenvalueBoundAt n t - keptWeightAt n t J : ℝ) : ℂ) • levelProjection J := by
    rw [← sum_levelProjection (n := n), Finset.smul_sum, typicalPartAt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Complex.ofReal_sub, sub_smul]
  rw [e]
  refine posSemidef_sum_smul _ posSemidef_levelProjection _ fun J => ?_
  unfold keptWeightAt
  split_ifs with h
  · exact sub_nonneg.mpr (levelWeights_le_boundAt n t h)
  · rw [sub_zero, eigenvalueBoundAt]
    exact (Real.exp_pos _).le

theorem keptFactorAt_mul :
    keptFactorAt n t * (keptFactorAt n t)ᴴ = typicalPartAt n t ∧
      (sqrtFactor (n := n))ᴴ * keptFactorAt n t = typicalPartAt n t := by
  refine ⟨?_, ?_⟩
  on_goal 2 => rw [sqrtFactor]
  all_goals
    rw [keptFactorAt, conjTranspose_sum_smul _ conjTranspose_levelProjection,
      sum_smul_mul_sum_smul _ levelProjection_mul, typicalPartAt]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Complex.ofReal_mul, keptWeightAt]
    split_ifs
    · rw [Real.mul_self_sqrt (levelWeights_nonneg J)]
    · rw [mul_zero]

end Levels

def trivialMarginal (e : Pair → Pair → Word) {n : ℕ}
    (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    Matrix (Unit × (Fin n → Pair)) (Unit × (Fin n → Pair)) ℂ :=
  (marginal e σ).submatrix (Equiv.uniqueProd (Fin n → Pair) Unit)
    (Equiv.uniqueProd (Fin n → Pair) Unit)

theorem marginal_statePow (e : Pair → Pair → Word) (n : ℕ) :
    marginal e (vecMulVec (statePow n) (star (statePow n))) =
      piKronecker fun _ : Fin n => singleMarginal e := by
  ext a a'
  simp only [marginal, Matrix.vecMulVec_apply, Pi.star_apply, piKronecker_apply, singleMarginal,
    statePow, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem trace_statePow (n : ℕ) :
    (vecMulVec (statePow n) (star (statePow n))).trace.re = 1 := by
  have e : (vecMulVec (statePow n) (star (statePow n))).trace = (rhoPow n).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, rhoPow]
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (wordEquiv n) _ _ fun p => rfl).symm
  rw [e, trace_rhoPow]

theorem fidelity_sq_le_quad {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) (v : ι → ℂ) :
    fidelity (vecMulVec v (star v)) σ ^ 2 ≤ (star v ⬝ᵥ (σ *ᵥ v)).re := by
  set M : Matrix ι Unit ℂ := Matrix.of fun i _ => v i with hMdef
  have hM : M * Mᴴ = vecMulVec v (star v) := by
    ext i j
    simp [hMdef, Matrix.mul_apply, Matrix.vecMulVec_apply]
  obtain ⟨T, hT, htr⟩ := exists_trace_eq_fidelity hσ M
  rw [hM] at htr
  set N := hσ.1.cfc Real.sqrt * T with hN
  set w : ι → ℂ := fun i => N i () with hw
  have hNN : N * Nᴴ = vecMulVec w (star w) := by
    ext i j
    simp [hw, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hz : star v ⬝ᵥ w = (fidelity (vecMulVec v (star v)) σ : ℂ) := by
    rw [← htr, Matrix.mul_assoc, ← hN]
    simp [hMdef, hw, Matrix.trace, Matrix.mul_apply, dotProduct]
  have hq := hT.dotProduct_mulVec_nonneg v
  have hq' : 0 ≤ (star v ⬝ᵥ ((σ - N * Nᴴ) *ᵥ v)).re := by
    simpa using (Complex.le_def.mp hq).1
  have hww : star v ⬝ᵥ (vecMulVec w (star w) *ᵥ v) = (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) := by
    simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsplit : star v ⬝ᵥ (σ *ᵥ v) =
      (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) + star v ⬝ᵥ ((σ - N * Nᴴ) *ᵥ v) := by
    rw [sub_mulVec, dotProduct_sub, hNN, hww]
    ring
  rw [hsplit, Complex.add_re, hz, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq]
  linarith

theorem posSemidef_smul_one_sub_of_unit {X : Type} [Fintype X] [DecidableEq X]
    {μ : Matrix Unit Unit ℂ} (hμ : μ.PosSemidef) (hμtr : μ.trace.re ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    {Y : Matrix X X ℂ}
    (h : (c • (μ ⊗ₖ (1 : Matrix X X ℂ)) -
      Y.submatrix (Equiv.uniqueProd X Unit) (Equiv.uniqueProd X Unit)).PosSemidef) :
    (c • (1 : Matrix X X ℂ) - Y).PosSemidef := by
  have hd : ((μ () ()).re : ℂ) = μ () () := Complex.conj_eq_iff_re.mp (hμ.1.apply () ())
  have haμ : μ.trace.re = (μ () ()).re := by simp [Matrix.trace]
  have e1 : μ = ((μ.trace.re : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    obtain ⟨⟩ := i
    obtain ⟨⟩ := j
    rw [haμ, hd]
    simp
  rw [e1, Matrix.smul_kronecker, Matrix.one_kronecker_one] at h
  have h2 : (c • (((μ.trace.re : ℝ) : ℂ) • (1 : Matrix X X ℂ)) - Y).PosSemidef := by
    refine (posSemidef_submatrix_equiv (Equiv.uniqueProd X Unit)).mp ?_
    convert h using 1
    ext x y
    simp [Matrix.one_apply, Prod.ext_iff]
  have h3 : ((c * (1 - μ.trace.re) : ℝ) • (1 : Matrix X X ℂ)).PosSemidef :=
    PosSemidef.one.smul (mul_nonneg hc (by linarith))
  convert h3.add h2 using 1
  ext i j
  by_cases hij : i = j
  · simp [hij]
    ring
  · simp [hij]

theorem smoothMinEntropy_trivial_ge {ε t : ℝ} (n : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : removedWeightAt n t ≤ ε ^ 2 / 2) :
    ((-Real.log (eigenvalueBoundAt n t) - Real.log 2 : ℝ) : EReal) ≤
      smoothMinEntropy true ε ((piKronecker fun _ : Fin n => singleMarginal cutAB).submatrix
        (Equiv.uniqueProd (Fin n → Pair) Unit) (Equiv.uniqueProd (Fin n → Pair) Unit)) := by
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hρ := posSemidef_piKronecker_singleMarginal (n := n)
  have hρtr : (piKronecker (fun _ : Fin n => singleMarginal cutAB)).trace.re = 1 := by
    rw [trace_piKronecker_singleMarginal, Complex.one_re]
  have hτ := posSemidef_typicalPartAt n t
  have hθpos : 0 < eigenvalueBoundAt n t := Real.exp_pos _
  have hδ1 : 0 < 1 - removedWeightAt n t := by linarith
  set c := 1 / (1 - removedWeightAt n t) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ≤ 2 := by
    rw [hc, div_le_iff₀ hδ1]
    linarith
  have hcδ : c * (1 - removedWeightAt n t) = 1 := by
    rw [hc]
    field_simp
  have hτ' : ((c : ℂ) • typicalPartAt n t).PosSemidef := by
    rw [ofReal_smul_eq]
    exact hτ.smul hc0.le
  have hB : ((Real.sqrt c : ℂ) • keptFactorAt n t) *
      ((Real.sqrt c : ℂ) • keptFactorAt n t)ᴴ = (c : ℂ) • typicalPartAt n t := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le,
      (keptFactorAt_mul n t).1]
  have hF' : Real.sqrt c * (1 - removedWeightAt n t) ≤
      fidelity (piKronecker (fun _ : Fin n => singleMarginal cutAB))
        ((c : ℂ) • typicalPartAt n t) := by
    have h := norm_trace_le_fidelity hρ hτ' sqrtFactor_mul_conjTranspose hB
    rw [Matrix.mul_smul, trace_smul, (keptFactorAt_mul n t).2, trace_typicalPartAt,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  set u := Equiv.uniqueProd (Fin n → Pair) Unit with hu
  have htransport : ∀ (a : ℂ) (Y : Matrix (Fin n → Pair) (Fin n → Pair) ℂ),
      a • (1 : Matrix (Unit × (Fin n → Pair)) (Unit × (Fin n → Pair)) ℂ) - Y.submatrix u u =
        (a • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) - Y).submatrix u u := by
    intro a Y
    ext x y
    simp [Matrix.one_apply]
  have hH : ((-Real.log (eigenvalueBoundAt n t) - Real.log 2 : ℝ) : EReal) ≤
      condMinEntropy (((c : ℂ) • typicalPartAt n t).submatrix u u) := by
    apply le_condMinEntropy
    refine ⟨1, PosSemidef.one, by simp, ?_⟩
    have e2 : Real.exp (-(-Real.log (eigenvalueBoundAt n t) - Real.log 2)) =
        2 * eigenvalueBoundAt n t := by
      rw [show -(-Real.log (eigenvalueBoundAt n t) - Real.log 2) =
          Real.log (eigenvalueBoundAt n t) + Real.log 2 by ring, Real.exp_add,
        Real.exp_log hθpos, Real.exp_log (by norm_num)]
      ring
    rw [e2, Matrix.one_kronecker_one, ← ofReal_smul_eq, htransport]
    refine (posSemidef_submatrix_equiv _).mpr ?_
    have h1 := posSemidef_boundAt_sub_typicalPartAt n t
    have h2 : (((2 - c) * eigenvalueBoundAt n t : ℝ) : ℂ) •
        (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) |>.PosSemidef := by
      rw [ofReal_smul_eq]
      exact PosSemidef.one.smul (mul_nonneg (by linarith) hθpos.le)
    have h3 := (h1.smul hc0.le).add h2
    convert h3 using 1
    rw [smul_sub, ← ofReal_smul_eq c ((eigenvalueBoundAt n t : ℂ) • 1), ← ofReal_smul_eq c,
      smul_smul, ← Complex.ofReal_mul]
    rw [show ((2 * eigenvalueBoundAt n t : ℝ) : ℂ) = ((c * eigenvalueBoundAt n t : ℝ) : ℂ) +
      (((2 - c) * eigenvalueBoundAt n t : ℝ) : ℂ) by push_cast; ring, add_smul]
    abel
  refine hH.trans (le_sSup ⟨_, ⟨(posSemidef_submatrix_equiv _).mpr hτ', ?_, ?_⟩, rfl⟩)
  · simp only [↓reduceIte]
    rw [trace_submatrix_equiv, trace_smul, smul_eq_mul, trace_typicalPartAt,
      ← Complex.ofReal_mul, Complex.ofReal_re, hcδ]
  · rw [purifiedDistance_submatrix _ hρ hτ']
    refine purifiedDistance_le_of_fidelity hρtr hε0.le ?_
    have hs := Real.sq_sqrt hc0.le
    have hs0 := Real.sqrt_nonneg c
    have h4 : (Real.sqrt c * (1 - removedWeightAt n t)) ^ 2 = 1 - removedWeightAt n t := by
      rw [mul_pow, hs]
      nlinarith
    have h5 := pow_le_pow_left₀ (mul_nonneg hs0 hδ1.le) hF' 2
    have h6 := sq_nonneg ε
    linarith

theorem cor_trivial_conditioning (ε γ l : ℝ) (L : ℕ → ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ : γ < 1) (hl : l < 1 / 1000) (hL : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ L n ≤ l * n) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ L n ≤ l * n ∧
      ∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ, σ.PosSemidef → σ.trace.re ≤ 1 →
        purifiedDistance (vecMulVec (statePow n) (star (statePow n))) σ ≤ γ →
        ¬ (smoothMinEntropy true ε
              (trivialMarginal cutAB (vecMulVec (statePow n) (star (statePow n)))) -
              (L n : EReal) ≤ condMinEntropy (trivialMarginal cutAB σ) ∧
          smoothMinEntropy true ε
              (trivialMarginal cutAC (vecMulVec (statePow n) (star (statePow n)))) -
              (L n : EReal) ≤ condMinEntropy (trivialMarginal cutAC σ)) := by
  set g := max γ 0
  have hg1 : g < 1 := max_lt hγ one_pos
  have hg0 : 0 ≤ g := le_max_right _ _
  have hg2 : 0 < 1 - g ^ 2 := by nlinarith
  set θ := (1 / 1000 - l) / 2 with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]
    linarith
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set t := θ / Real.log 3 with ht
  have ht0 : 0 < t := div_pos hθ0 h3
  have htl : t * Real.log 3 = θ := by
    rw [ht]
    field_simp
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max ((Real.log 2 + 1) / θ)
    (Real.log (2 / ε ^ 2) / (2 * t ^ 2))) (2000000 * Real.log (1 / (1 - g ^ 2))))
  obtain ⟨n, hNn, hLn⟩ := hL (max N M)
  have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N M).trans hNn)
  refine ⟨n, (le_max_left N M).trans hNn, hLn, ?_⟩
  rintro σ hσ htr hP ⟨hAB, hAC⟩
  have hn1 : (Real.log 2 + 1) / θ < n :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hM).trans_le hMn
  have hn2 : Real.log (2 / ε ^ 2) / (2 * t ^ 2) < n :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hM).trans_le hMn
  have hn3 : 2000000 * Real.log (1 / (1 - g ^ 2)) < n :=
    ((le_max_right _ _).trans_lt hM).trans_le hMn
  have hδ : removedWeightAt n t ≤ ε ^ 2 / 2 := by
    refine (removedWeightAt_le n t ht0.le).trans ?_
    have hpos : 0 < ε ^ 2 / 2 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    have e : Real.log (ε ^ 2 / 2) = -Real.log (2 / ε ^ 2) := by
      rw [← Real.log_inv, inv_div]
    rw [e, neg_le_neg_iff]
    have h2t : 0 < 2 * t ^ 2 := by positivity
    have h := (div_lt_iff₀ h2t).mp hn2
    linarith
  have hH := smoothMinEntropy_trivial_ge n hε0 hε1 hδ
  have hlog : -Real.log (eigenvalueBoundAt n t) =
      n * (Real.log 2 + Real.log 3 / 2 - t * Real.log 3) := by
    rw [eigenvalueBoundAt_eq, Real.log_exp, neg_neg]
  have hrate : (n : ℝ) * rate + 1 ≤ -Real.log (eigenvalueBoundAt n t) - Real.log 2 - L n := by
    rw [hlog, htl]
    unfold rate
    have h := (div_lt_iff₀ hθ0).mp hn1
    have hnθ : (n : ℝ) * θ = n * (1 / 1000 - l) / 2 := by
      rw [hθ]
      ring
    linarith
  have hx : ((n * rate + 1 : ℝ) : EReal) ≤
      ((-Real.log (eigenvalueBoundAt n t) - Real.log 2 - L n : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr hrate
  have hsub : ((-Real.log (eigenvalueBoundAt n t) - Real.log 2 - L n : ℝ) : EReal) ≤
      smoothMinEntropy true ε ((piKronecker fun _ : Fin n => singleMarginal cutAB).submatrix
        (Equiv.uniqueProd (Fin n → Pair) Unit) (Equiv.uniqueProd (Fin n → Pair) Unit)) -
        (L n : EReal) := by
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub hH le_rfl
  have hu1 : trivialMarginal cutAB (vecMulVec (statePow n) (star (statePow n))) =
      (piKronecker fun _ : Fin n => singleMarginal cutAB).submatrix
        (Equiv.uniqueProd (Fin n → Pair) Unit) (Equiv.uniqueProd (Fin n → Pair) Unit) := by
    rw [trivialMarginal, marginal_statePow]
  have hu2 : trivialMarginal cutAC (vecMulVec (statePow n) (star (statePow n))) =
      (piKronecker fun _ : Fin n => singleMarginal cutAB).submatrix
        (Equiv.uniqueProd (Fin n → Pair) Unit) (Equiv.uniqueProd (Fin n → Pair) Unit) := by
    rw [trivialMarginal, marginal_statePow, singleMarginal_cutAC, ← singleMarginal_cutAB]
  rw [hu1] at hAB
  rw [hu2] at hAC
  have hRB := hx.trans (hsub.trans hAB)
  have hRC := hx.trans (hsub.trans hAC)
  obtain ⟨μ, hμ, hμtr, hpos⟩ := mem_minEntropyFeasible_of_le_condMinEntropy hRB one_pos
  obtain ⟨μ', hμ', hμ'tr, hpos'⟩ := mem_minEntropyFeasible_of_le_condMinEntropy hRC one_pos
  rw [show (n : ℝ) * rate + 1 - 1 = n * rate by ring, trivialMarginal] at hpos hpos'
  have hB1 := posSemidef_smul_one_sub_of_unit hμ hμtr (Real.exp_pos _).le hpos
  have hB2 := posSemidef_smul_one_sub_of_unit hμ' hμ'tr (Real.exp_pos _).le hpos'
  have hov := B0031.no_simultaneous_smoothing n σ hσ htr (Or.inr ⟨hB1, hB2⟩)
  have hF2 := (fidelity_sq_le_quad hσ (statePow n)).trans hov.2.2
  have hlow : Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤
      purifiedDistance (vecMulVec (statePow n) (star (statePow n))) σ := by
    rw [purifiedDistance_eq_of_trace (trace_statePow n)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hexp : Real.exp (-(n : ℝ) / 2000000) < 1 - g ^ 2 := by
    rw [← Real.exp_log hg2]
    apply Real.exp_lt_exp.mpr
    have e : Real.log (1 - g ^ 2) = -Real.log (1 / (1 - g ^ 2)) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [e]
    linarith
  have hgl : g < Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) := by
    rw [← Real.sqrt_sq hg0]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hγg : γ ≤ g := le_max_left _ _
  linarith

end P0009Chain
