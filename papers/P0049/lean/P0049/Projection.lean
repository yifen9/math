module

public import P0049.Tail

@[expose] public section

namespace P0049

open B0155 Matrix Finset Filter Topology

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S] {q : S → S → ℝ}

theorem generator_isHermitian_of (hq : IsReversibleRates q) : (generator q).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact generator_isSymm hq.1

def chainEigenvector (hq : IsReversibleRates q) (j a : S) : ℝ :=
  (generator_isHermitian_of hq).eigenvectorBasis j a

def chainEigenvalue (hq : IsReversibleRates q) (j : S) : ℝ :=
  (generator_isHermitian_of hq).eigenvalues j

def chainProjection (hq : IsReversibleRates q) (κ : ℝ) (f : S → ℝ) : S → ℝ := fun y =>
  ∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = κ),
    (∑ a, chainEigenvector hq j a * f a) * chainEigenvector hq j y

def startDensity (x : S) : S → ℝ := fun y => (if y = x then (Fintype.card S : ℝ) else 0) - 1

theorem chainEigenvector_eigen (hq : IsReversibleRates q) (j : S) :
    generator q *ᵥ chainEigenvector hq j = chainEigenvalue hq j • chainEigenvector hq j :=
  (generator_isHermitian_of hq).mulVec_eigenvectorBasis j

theorem sum_chainEigenvector_mul (hq : IsReversibleRates q) (a b : S) :
    ∑ j, chainEigenvector hq j a * chainEigenvector hq j b = if a = b then 1 else 0 := by
  have hU := mem_unitaryGroup_iff.1 (generator_isHermitian_of hq).eigenvectorUnitary.2
  have h := congrFun (congrFun hU a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.star_apply, IsHermitian.eigenvectorUnitary_apply, chainEigenvector] using h

theorem sum_chainEigenvector_eq_zero (hq : IsReversibleRates q) {j : S}
    (hj : chainEigenvalue hq j ≠ 0) : ∑ a, chainEigenvector hq j a = 0 := by
  have hs := sum_mulVec_mul_of_isSymm (generator_isSymm hq.1) (chainEigenvector hq j)
    (fun _ => (1 : ℝ))
  rw [chainEigenvector_eigen hq j, generator_mulVec_one] at hs
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero] at hs
  rw [← Finset.mul_sum] at hs
  exact (mul_eq_zero.1 hs).resolve_left hj

theorem transitionMatrix_chain_apply (hq : IsReversibleRates q) (t : ℝ) (a b : S) :
    transitionMatrix (generator q) t a b =
      ∑ j, Real.exp (-chainEigenvalue hq j * t) *
        (chainEigenvector hq j a * chainEigenvector hq j b) := by
  have h := transitionMatrix_apply_of_sum_eigen hq
    (fun j y => chainEigenvector hq j a * chainEigenvector hq j y) (chainEigenvalue hq)
    (fun j => by
      rw [show (fun y => chainEigenvector hq j a * chainEigenvector hq j y) =
        chainEigenvector hq j a • chainEigenvector hq j from rfl, Matrix.mulVec_smul,
        chainEigenvector_eigen hq j, smul_comm])
    one_ne_zero a (fun y => by rw [sum_chainEigenvector_mul hq a y]; simp [eq_comm]) t b
  rw [h, div_one]

theorem sum_zero_chainEigenvector_mul (hq : IsReversibleRates q)
    (hker : ∀ f : S → ℝ, generator q *ᵥ f = 0 → ∀ a b, f a = f b) (x y : S) :
    ∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = 0),
      chainEigenvector hq j x * chainEigenvector hq j y = 1 / (Fintype.card S : ℝ) := by
  have hconst : ∀ j, chainEigenvalue hq j = 0 → ∀ a b,
      chainEigenvector hq j a = chainEigenvector hq j b := by
    intro j hj
    refine hker _ ?_
    rw [chainEigenvector_eigen hq j, hj, zero_smul]
  have hN : (0 : ℝ) < Fintype.card S := by
    have : Nonempty S := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  have hrow : ∑ y', ∑ j, chainEigenvector hq j x * chainEigenvector hq j y' = 1 := by
    simp only [sum_chainEigenvector_mul hq x, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm] at hrow
  simp only [← Finset.mul_sum] at hrow
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => chainEigenvalue hq j = 0)] at hrow
  have h0 : ∑ j ∈ univ.filter (fun j => ¬chainEigenvalue hq j = 0),
      chainEigenvector hq j x * ∑ i, chainEigenvector hq j i = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [sum_chainEigenvector_eq_zero hq (Finset.mem_filter.1 hj).2, mul_zero]
  rw [h0, add_zero] at hrow
  have h1 : ∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = 0),
      chainEigenvector hq j x * ∑ i, chainEigenvector hq j i =
      (Fintype.card S : ℝ) * ∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = 0),
        chainEigenvector hq j x * chainEigenvector hq j y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hc := hconst j (Finset.mem_filter.1 hj).2
    rw [Finset.sum_congr rfl fun i _ => hc i x, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hc y x]
    ring
  rw [h1] at hrow
  rw [eq_div_iff hN.ne']
  linarith

theorem transitionMatrix_chain_sub (hq : IsReversibleRates q)
    (hker : ∀ f : S → ℝ, generator q *ᵥ f = 0 → ∀ a b, f a = f b) (t : ℝ) (x y : S) :
    transitionMatrix (generator q) t x y - 1 / (Fintype.card S : ℝ) =
      ∑ j ∈ univ.filter (fun j => ¬chainEigenvalue hq j = 0), Real.exp (-chainEigenvalue hq j * t) *
        (chainEigenvector hq j x * chainEigenvector hq j y) := by
  rw [transitionMatrix_chain_apply hq, ← Finset.sum_filter_add_sum_filter_not univ
    (fun j => chainEigenvalue hq j = 0), ← sum_zero_chainEigenvector_mul hq hker x y]
  have h0 : ∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = 0),
      Real.exp (-chainEigenvalue hq j * t) * (chainEigenvector hq j x * chainEigenvector hq j y) =
      ∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = 0),
        chainEigenvector hq j x * chainEigenvector hq j y :=
    Finset.sum_congr rfl fun j hj => by
      rw [(Finset.mem_filter.1 hj).2, neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [h0]
  ring

theorem tendsto_exp_mul_transitionMatrix_sub (hq : IsReversibleRates q)
    (hker : ∀ f : S → ℝ, generator q *ᵥ f = 0 → ∀ a b, f a = f b) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ j, chainEigenvalue hq j = 0 ∨ κ ≤ chainEigenvalue hq j) (x y : S) :
    Tendsto (fun t => Real.exp (κ * t) *
        (transitionMatrix (generator q) t x y - 1 / (Fintype.card S : ℝ))) atTop
      (𝓝 (∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = κ),
        chainEigenvector hq j x * chainEigenvector hq j y)) := by
  have hf : (fun t => Real.exp (κ * t) *
      (transitionMatrix (generator q) t x y - 1 / (Fintype.card S : ℝ))) =
      fun t => ∑ j ∈ univ.filter (fun j => ¬chainEigenvalue hq j = 0),
        Real.exp (-((chainEigenvalue hq j - κ) * t)) *
        (chainEigenvector hq j x * chainEigenvector hq j y) := by
    funext t
    rw [transitionMatrix_chain_sub hq hker, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hlim : ∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = κ),
      chainEigenvector hq j x * chainEigenvector hq j y =
      ∑ j ∈ univ.filter (fun j => ¬chainEigenvalue hq j = 0), if chainEigenvalue hq j = κ then
        chainEigenvector hq j x * chainEigenvector hq j y else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
    constructor
    · intro h
      exact ⟨by rw [h]; exact hκ.ne', h⟩
    · intro h
      exact h.2
  rw [hf, hlim]
  refine tendsto_finsetSum _ fun j hj => ?_
  by_cases hjκ : chainEigenvalue hq j = κ
  · simp only [hjκ, sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul, ite_true]
    exact tendsto_const_nhds
  · simp only [hjκ, ↓reduceIte]
    have hpos : 0 < chainEigenvalue hq j - κ := by
      rcases hgap j with h | h
      · exact absurd h (Finset.mem_filter.1 hj).2
      · exact sub_pos.2 (lt_of_le_of_ne h (Ne.symm hjκ))
    simpa using (tendsto_exp_neg_mul hpos).mul_const
      (chainEigenvector hq j x * chainEigenvector hq j y)

theorem chainProjection_startDensity (hq : IsReversibleRates q) {κ : ℝ} (hκ : κ ≠ 0)
    (x y : S) :
    chainProjection hq κ (startDensity x) y = (Fintype.card S : ℝ) *
      ∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = κ),
        chainEigenvector hq j x * chainEigenvector hq j y := by
  unfold chainProjection
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : chainEigenvalue hq j ≠ 0 := by rw [(Finset.mem_filter.1 hj).2]; exact hκ
  have h : ∑ a, chainEigenvector hq j a * startDensity x a =
      (Fintype.card S : ℝ) * chainEigenvector hq j x := by
    simp only [startDensity, mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_chainEigenvector_eq_zero hq hj0, sub_zero]
    ring
  rw [h]
  ring

theorem cor_spectral_projection [Nonempty S] (hq : IsReversibleRates q)
    (hker : ∀ f : S → ℝ, generator q *ᵥ f = 0 → ∀ a b, f a = f b) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ j, chainEigenvalue hq j = 0 ∨ κ ≤ chainEigenvalue hq j) :
    (∀ x : S, Tendsto (fun t => Real.exp (κ * t) *
        totalVariation (transitionMatrix (generator q) t x) fun _ => 1 / (Fintype.card S : ℝ))
      atTop (𝓝 ((∑ y, |chainProjection hq κ (startDensity x) y|) / Fintype.card S / 2))) ∧
    Tendsto (fun t => Real.exp (κ * t) * worstCaseDistance (generator q) t) atTop
      (𝓝 (⨆ x : S, (∑ y, |chainProjection hq κ (startDensity x) y|) / Fintype.card S / 2)) := by
  have hx : ∀ x : S, Tendsto (fun t => Real.exp (κ * t) *
      totalVariation (transitionMatrix (generator q) t x) fun _ => 1 / (Fintype.card S : ℝ))
      atTop (𝓝 ((∑ y, |chainProjection hq κ (startDensity x) y|) / Fintype.card S / 2)) := by
    intro x
    have hN : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
    have hN0 : (Fintype.card S : ℝ) ≠ 0 := hN.ne'
    have hval : (∑ y, |chainProjection hq κ (startDensity x) y|) / Fintype.card S / 2 =
        (∑ y, |∑ j ∈ univ.filter (fun j => chainEigenvalue hq j = κ),
          chainEigenvector hq j x * chainEigenvector hq j y|) / 2 := by
      simp only [chainProjection_startDensity hq hκ.ne', abs_mul, abs_of_pos hN,
        ← Finset.mul_sum]
      field_simp
    have hfun : (fun t => Real.exp (κ * t) *
        totalVariation (transitionMatrix (generator q) t x) fun _ => 1 / (Fintype.card S : ℝ)) =
        fun t => (∑ y, |Real.exp (κ * t) *
          (transitionMatrix (generator q) t x y - 1 / (Fintype.card S : ℝ))|) / 2 := by
      funext t
      unfold totalVariation
      simp only [abs_mul, abs_of_pos (Real.exp_pos _), ← Finset.mul_sum]
      ring
    rw [hval, hfun]
    exact (tendsto_finsetSum _ fun y _ =>
      (tendsto_exp_mul_transitionMatrix_sub hq hker hκ hgap x y).abs).div_const 2
  refine ⟨hx, ?_⟩
  have hfun : (fun t => Real.exp (κ * t) * worstCaseDistance (generator q) t) =
      fun t => univ.sup' univ_nonempty fun x => Real.exp (κ * t) *
        totalVariation (transitionMatrix (generator q) t x) fun _ => 1 / (Fintype.card S : ℝ) := by
    funext t
    rw [Finset.sup'_univ_eq_ciSup, worstCaseDistance, Real.mul_iSup_of_nonneg (Real.exp_pos _).le]
  rw [hfun, ← Finset.sup'_univ_eq_ciSup]
  exact Filter.Tendsto.finset_sup'_nhds_apply univ_nonempty fun x _ => hx x

end

end P0049
