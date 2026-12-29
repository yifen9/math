module

public import P0031Rigidity.Theorems

public section

namespace P0031Rigidity

open Finset Matrix B0034.Statements B0092.Statements NumberField

universe u

section Basic

variable {K : Type*} [Field K] {n : ℕ}

theorem matrix_eq_zero_of_rank_eq_zero (A : Matrix (Fin n) (Fin n) K) (h : A.rank = 0) :
    A = 0 := by
  unfold Matrix.rank at h
  have h₁ : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  have h₂ : A.mulVecLin = 0 := LinearMap.range_eq_bot.1 h₁
  classical
  ext i j
  have h₃ := congrArg (fun f => f (Pi.single j 1) i) h₂
  simpa [Matrix.mulVec_single] using h₃

theorem rank_eq_one_of_apply_ne_zero (A : Matrix (Fin 1) (Fin 1) K)
    (h : A default default ≠ 0) : A.rank = 1 := by
  have h1 := (B0034.det_ne_zero_iff_rank_eq A).mp (by rw [Matrix.det_unique]; exact h)
  rwa [Fintype.card_fin] at h1

theorem le_zero_of_forall_le_mul {T : ℝ} (h : ∀ ε : ℝ, 0 < ε → T ≤ ε * n) : T ≤ 0 := by
  by_contra hT0
  have hT : 0 < T := not_le.mp hT0
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := h (T / ((n : ℝ) + 1)) (div_pos hT hn1)
  have h2 : T / ((n : ℝ) + 1) * n + T / ((n : ℝ) + 1) = T := by
    rw [← mul_add_one, div_mul_cancel₀ T hn1.ne']
  have h3 : 0 < T / ((n : ℝ) + 1) := div_pos hT hn1
  linarith

end Basic

section NumberField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem maxMinorAbs_zero (v : FinitePlace K) :
    B0092.maxMinorAbs v (0 : Matrix (Fin n) (Fin n) K) = 1 := by
  have hX : ∀ {k : ℕ} (f g : Fin k → Fin n),
      (0 : Matrix (Fin n) (Fin n) K).submatrix f g = 0 := fun _ _ => by
    ext
    simp
  apply le_antisymm _ (B0092.one_le_maxMinorAbs v 0)
  refine sup'_le _ _ fun p _ => ?_
  show v (minor (0 : Matrix (Fin n) (Fin n) K) p.1 p.2) ≤ 1
  unfold minor
  split_ifs
  · rw [hX]
    by_cases hne : Nonempty (Fin p.1.card)
    · rw [Matrix.det_zero, map_zero]
      exact zero_le_one
    · have := not_nonempty_iff.mp hne
      exact le_of_eq (by rw [Matrix.det_isEmpty, map_one])
  · rw [map_zero]
    exact zero_le_one

theorem finiteHeight_eq_zero_of_isIntegral (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, IsIntegral ℤ (A i j)) : B0092.finiteHeight A = 0 := by
  have h : ∀ v : FinitePlace K, Real.log (B0092.maxMinorAbs v A) = 0 := by
    intro v
    have h1 := B0092.maxMinorAbs_add_le v 0 A fun i j =>
      B0092.abv_le_one_of_isIntegral v (hA i j)
    rw [zero_add, maxMinorAbs_zero] at h1
    rw [le_antisymm h1 (B0092.one_le_maxMinorAbs v A), Real.log_one]
  unfold B0092.finiteHeight
  rw [finsum_congr h, finsum_zero]

theorem graphHeight_zero : graphHeight (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  have h0 : B0092.finiteHeight (0 : Matrix (Fin n) (Fin n) K) = 0 :=
    finiteHeight_eq_zero_of_isIntegral 0 fun _ _ => by
      rw [Matrix.zero_apply]
      exact isIntegral_zero
  rw [B0092.graphHeight_eq, h0]
  simp

end NumberField

section Equality

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

theorem cor_theta_eq_zero_iff (A : Matrix (Fin n) (Fin n) K) :
    ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) = 0 ↔
      IsMonomial A ∧ ∀ i j, A i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ A i j ^ k = 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · intro h
    obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = Real.log 2 / (4 * ((n : ℝ) + 1)) := ⟨_, rfl⟩
    have hε : 0 < ε := by
      rw [hε_def]
      exact div_pos hlog (by positivity)
    have hεm : ε * (4 * ((n : ℝ) + 1)) = Real.log 2 := by
      rw [hε_def]
      exact div_mul_cancel₀ _ (by positivity)
    obtain ⟨δ, hδ, hK⟩ := thm_near_minimal_height.{u} K ε hε
    obtain ⟨P, hP, hζ, -, hr⟩ :=
      (hK n A).2.1 (h.le.trans (mul_nonneg hδ.le (Nat.cast_nonneg n)))
    have hr1 : ((A - P).rank : ℝ) < 1 := by
      refine hr.trans_lt ?_
      rw [div_lt_one hlog]
      have hεn : 0 ≤ ε * n := mul_nonneg hε.le (Nat.cast_nonneg n)
      linarith
    have h0 : (A - P).rank = 0 := by
      have : (A - P).rank < 1 := by exact_mod_cast hr1
      omega
    have hAP : A = P := sub_eq_zero.mp (matrix_eq_zero_of_rank_eq_zero (A - P) h0)
    rw [hAP]
    exact ⟨hP, hζ⟩
  · rintro ⟨hA, hζ⟩
    refine le_antisymm (le_zero_of_forall_le_mul (n := n) fun ε hε => ?_)
      (B0092.theta_nonneg A)
    obtain ⟨δ, hδ, hK⟩ := thm_near_minimal_height.{u} K ε hε
    refine (hK n A).2.2 A hA hζ ?_
    rw [sub_self, graphHeight_zero]
    exact mul_nonneg hδ.le (Nat.cast_nonneg n)

theorem cor_theta_eq_zero_iff_rank_height (A : Matrix (Fin n) (Fin n) K) :
    ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) = 0 ↔
      A.rank = n ∧ graphHeight A = Real.log 2 / 2 * n := by
  have h1 : (A.rank : ℝ) ≤ n := by
    have := Matrix.rank_le_width A
    exact_mod_cast this
  have h2 := B0092.log_two_div_two_mul_rank_le A
  constructor
  · intro h
    have hr : (A.rank : ℝ) = n := by linarith
    refine ⟨by exact_mod_cast hr, ?_⟩
    rw [hr] at h
    linarith
  · rintro ⟨hr, hh⟩
    rw [hr, hh]
    ring

theorem cor_torsion_monomial_iff (A : Matrix (Fin n) (Fin n) K) :
    (IsMonomial A ∧ ∀ i j, A i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ A i j ^ k = 1) ↔
      A.rank = n ∧ graphHeight A = Real.log 2 / 2 * n :=
  (cor_theta_eq_zero_iff A).symm.trans (cor_theta_eq_zero_iff_rank_height A)

end Equality

section Sequence

open Filter

variable {K : Type u} [Field K] [NumberField K]

theorem cor_theta_sequence_iff (d : ℕ → ℕ) (A : ∀ k, Matrix (Fin (d k)) (Fin (d k)) K) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ((d k : ℝ) - (A k).rank) + (graphHeight (A k) - Real.log 2 / 2 * (A k).rank) ≤
        ε * d k) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ P : Matrix (Fin (d k)) (Fin (d k)) K, IsMonomial P ∧
      (∀ i j, P i j ≠ 0 → ∃ m : ℕ, 0 < m ∧ P i j ^ m = 1) ∧
      graphHeight (A k - P) ≤ ε * d k ∧ ((A k - P).rank : ℝ) ≤ ε * d k := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  constructor
  · intro h ε hε
    have hε' : 0 < ε * Real.log 2 / 2 := div_pos (mul_pos hε hlog) two_pos
    have hεε : ε * Real.log 2 / 2 ≤ ε := by nlinarith
    obtain ⟨δ, hδ, hK⟩ := thm_near_minimal_height.{u} K _ hε'
    filter_upwards [h δ hδ] with k hk
    obtain ⟨P, hP, hζ, hh, hr⟩ := (hK (d k) (A k)).2.1 hk
    refine ⟨P, hP, hζ, hh.trans (mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg _)), ?_⟩
    have e : 2 * (ε * Real.log 2 / 2) * (d k : ℝ) / Real.log 2 = ε * d k := by
      rw [div_eq_iff hlog.ne']
      ring
    rwa [e] at hr
  · intro h ε hε
    obtain ⟨δ, hδ, hK⟩ := thm_near_minimal_height.{u} K ε hε
    filter_upwards [h δ hδ] with k hk
    obtain ⟨P, hP, hζ, hh, -⟩ := hk
    exact (hK (d k) (A k)).2.2 P hP hζ hh

end Sequence

section Root

variable {K : Type*} [Field K] [NumberField K]

theorem isIntegral_of_pow_eq_two {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] {x : L}
    {l : ℕ} (hl : 0 < l) (hx : x ^ l = 2) : IsIntegral R x :=
  IsIntegral.of_pow hl (by
    rw [hx, ← one_add_one_eq_two]
    exact isIntegral_one.add isIntegral_one)

omit [NumberField K] in
theorem norm_sq_embedding_of_pow_eq_two (σ : K →+* ℂ) {x : K} {l : ℕ} (hl : 0 < l)
    (hx : x ^ l = 2) : ‖σ x‖ ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / l) := by
  have h2 : ‖σ x‖ ^ l = 2 := by
    rw [← norm_pow, ← map_pow, hx, map_ofNat]
    exact_mod_cast Complex.norm_natCast 2
  have h3 := Real.pow_rpow_inv_natCast (norm_nonneg (σ x)) hl.ne'
  rw [h2] at h3
  rw [← h3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

theorem graphHeight_of_pow_eq_two {x : K} {l : ℕ} (hl : 0 < l) (hx : x ^ l = 2)
    (A : Matrix (Fin 1) (Fin 1) K) (hA : ∀ i j, A i j = x) :
    graphHeight A = Real.log (1 + 2 ^ ((2 : ℝ) / l)) / 2 := by
  have hre : ∀ σ : K →+* ℂ, ((1 + (A.map σ)ᴴ * A.map σ).det).re = 1 + ‖σ x‖ ^ 2 := by
    intro σ
    have e : (1 + (A.map σ)ᴴ * A.map σ).det = ((1 + ‖σ x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.map_apply, hA, Complex.star_def,
        Complex.conj_mul']
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
    rw [e, Complex.ofReal_re]
  have hint : ∀ i j, IsIntegral ℤ (A i j) := fun i j => by
    rw [hA i j]
    exact isIntegral_of_pow_eq_two hl hx
  have hsum : ∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re) =
      Module.finrank ℚ K * Real.log (1 + 2 ^ ((2 : ℝ) / l)) := by
    simp only [hre, norm_sq_embedding_of_pow_eq_two _ hl hx, sum_const, card_univ, nsmul_eq_mul]
    rw [NumberField.Embeddings.card K ℂ]
  rw [B0092.graphHeight_eq, hsum, finiteHeight_eq_zero_of_isIntegral A hint, add_zero]
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  field_simp

theorem cor_theta_of_pow_eq_two {x : K} {l : ℕ} (hl : 0 < l) (hx : x ^ l = 2)
    (A : Matrix (Fin 1) (Fin 1) K) (hA : ∀ i j, A i j = x) :
    ((1 : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) =
      Real.log ((1 + 2 ^ ((2 : ℝ) / l)) / 2) / 2 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne'] at hx
    exact two_ne_zero hx.symm
  have hr : A.rank = 1 := rank_eq_one_of_apply_ne_zero A (by rw [hA]; exact hx0)
  rw [hr, graphHeight_of_pow_eq_two hl hx A hA, Nat.cast_one,
    Real.log_div (by positivity) (by norm_num)]
  ring

theorem log_two_div_two_le_graphHeight_sub {x : K} {l : ℕ} (hx : x ^ l = 2)
    (A : Matrix (Fin 1) (Fin 1) K) (hA : ∀ i j, A i j = x) (P : Matrix (Fin 1) (Fin 1) K)
    (hP : IsMonomial P) (hζ : ∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) :
    Real.log 2 / 2 ≤ graphHeight (A - P) := by
  obtain ⟨j, hj, -⟩ := hP.1 default
  have hj0 : j = default := Subsingleton.elim _ _
  rw [hj0] at hj
  obtain ⟨k, hk, hpk⟩ := hζ default default hj
  have hne : (A - P) default default ≠ 0 := by
    rw [Matrix.sub_apply, hA]
    intro h
    have hxe : x = P default default := sub_eq_zero.mp h
    have h2 : (2 : K) ^ k = 1 := by
      rw [← hx, ← pow_mul, mul_comm, pow_mul, hxe, hpk, one_pow]
    have h3 : ((2 ^ k : ℕ) : K) = ((1 : ℕ) : K) := by
      push_cast
      exact h2
    have h4 : 2 ^ k = 1 := Nat.cast_injective h3
    have h5 := Nat.le_self_pow hk.ne' 2
    rw [h4] at h5
    exact absurd h5 (by norm_num)
  have h := B0092.log_two_div_two_mul_rank_le (A - P)
  rw [rank_eq_one_of_apply_ne_zero (A - P) hne, Nat.cast_one, mul_one] at h
  exact h

theorem exists_numberField_pow_eq_two (l : ℕ) (hl : 0 < l) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (x : K), x ^ l = 2 := by
  have hz : ((2 : ℂ) ^ ((l : ℂ)⁻¹)) ^ l = 2 := Complex.cpow_nat_inv_pow 2 hl.ne'
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(2 : ℂ) ^ ((l : ℂ)⁻¹)}) :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_of_pow_eq_two hl hz)
  have : CharZero (IntermediateField.adjoin ℚ {(2 : ℂ) ^ ((l : ℂ)⁻¹)}) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  refine ⟨IntermediateField.adjoin ℚ {(2 : ℂ) ^ ((l : ℂ)⁻¹)}, inferInstance, { },
    IntermediateField.AdjoinSimple.gen ℚ _, ?_⟩
  apply (algebraMap (IntermediateField.adjoin ℚ {(2 : ℂ) ^ ((l : ℂ)⁻¹)}) ℂ).injective
  rw [map_pow, map_ofNat]
  exact hz

theorem cor_root_two_example (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (A : Matrix (Fin 1) (Fin 1) K) (l : ℕ),
      0 < l ∧ A default default ^ l = 2 ∧
      ((1 : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤ δ ∧
      ∀ P : Matrix (Fin 1) (Fin 1) K, IsMonomial P →
        (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) →
        Real.log 2 / 2 ≤ graphHeight (A - P) := by
  obtain ⟨l, hl_def⟩ : ∃ l : ℕ, l = ⌈1 / δ⌉₊ + 1 := ⟨_, rfl⟩
  have hl : 0 < l := by omega
  obtain ⟨K, _, _, x, hx⟩ := exists_numberField_pow_eq_two l hl
  have hA : ∀ i j, (Matrix.of fun _ _ => x : Matrix (Fin 1) (Fin 1) K) i j = x :=
    fun i j => Matrix.of_apply _ i j
  refine ⟨K, inferInstance, inferInstance, Matrix.of fun _ _ => x, l, hl, by rw [hA]; exact hx,
    ?_, fun P hP hζ => log_two_div_two_le_graphHeight_sub hx _ hA P hP hζ⟩
  rw [cor_theta_of_pow_eq_two hl hx _ hA]
  have h3 : 1 / δ ≤ (l : ℝ) := by
    rw [hl_def]
    push_cast
    linarith [Nat.le_ceil (1 / δ)]
  have h2 : 1 ≤ (l : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right h3 hδ.le
    rwa [one_div, inv_mul_cancel₀ hδ.ne'] at this
  have hb : (4 : ℝ) ≤ (1 + 4 * δ) ^ l := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 4 * δ by linarith) l
    linarith
  have hyl : ((2 : ℝ) ^ ((2 : ℝ) / l)) ^ l = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hl.ne'), Real.rpow_two]
    norm_num
  have hy : (2 : ℝ) ^ ((2 : ℝ) / l) ≤ 1 + 4 * δ :=
    le_of_pow_le_pow_left₀ hl.ne' (by linarith) (by rw [hyl]; exact hb)
  have hlog := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < (1 + 2 ^ ((2 : ℝ) / l)) / 2 by positivity)
  linarith

theorem cor_no_uniform_modulus :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
        ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤ δ * n →
          ∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧
            (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) ∧
            graphHeight (A - P) ≤ ε * n := by
  intro h
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨δ, hδ, hK⟩ := h (Real.log 2 / 4) (by linarith)
  obtain ⟨K, _, _, A, _, -, -, hΘ, hfar⟩ := cor_root_two_example δ hδ
  obtain ⟨P, hP, hζ, hh⟩ := hK K 1 A (by rw [Nat.cast_one, mul_one]; exact hΘ)
  have := hfar P hP hζ
  rw [Nat.cast_one, mul_one] at hh
  linarith

end Root

section Example

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem rank_example_eq_one (x : K) : (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).rank = 1 := by
  have hdet : (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).det = 0 := by
    rw [Matrix.det_fin_two_of]
    ring
  have hle : (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).rank ≤ 2 :=
    Matrix.rank_le_width (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K)
  have hne2 : (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).rank ≠ 2 := by
    intro h
    exact (B0034.det_ne_zero_iff_rank_eq (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K)).mpr
      (by rw [h, Fintype.card_fin]) hdet
  have hne0 : (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).rank ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun (matrix_eq_zero_of_rank_eq_zero _ h) 0) 0
    simp at h0
  omega

theorem graphHeight_example_of_sq_eq_two {x : K} (hx : x ^ 2 = 2) :
    graphHeight (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K) = Real.log 2 := by
  have hre : ∀ σ : K →+* ℂ, ((1 + ((!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).map σ)ᴴ *
      (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).map σ).det).re = 4 := by
    intro σ
    have hn : ‖σ x‖ ^ 2 = 2 := by
      rw [← norm_pow, ← map_pow, hx, map_ofNat]
      exact_mod_cast Complex.norm_natCast 2
    have h3 : star (σ x) * σ x = 2 := by
      rw [Complex.star_def, Complex.conj_mul']
      exact_mod_cast hn
    set B := (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).map σ with hB
    have e00 : (1 + Bᴴ * B) 0 0 = 1 + 1 := by
      simp [hB, Matrix.mul_apply, Fin.sum_univ_two]
    have e01 : (1 + Bᴴ * B) 0 1 = σ x := by
      simp [hB, Matrix.mul_apply, Fin.sum_univ_two]
    have e10 : (1 + Bᴴ * B) 1 0 = star (σ x) := by
      simp [hB, Matrix.mul_apply, Fin.sum_univ_two]
    have e11 : (1 + Bᴴ * B) 1 1 = 1 + star (σ x) * σ x := by
      simp [hB, Matrix.mul_apply, Fin.sum_univ_two]
    have e : (1 + Bᴴ * B).det = 4 := by
      rw [Matrix.det_fin_two, e00, e01, e10, e11]
      linear_combination h3
    rw [e]
    norm_num
  have hint : ∀ i j, IsIntegral ℤ ((!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K) i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [isIntegral_one, isIntegral_zero, isIntegral_of_pow_eq_two (R := ℤ) two_pos hx]
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  rw [B0092.graphHeight_eq, finiteHeight_eq_zero_of_isIntegral _ hint, add_zero]
  simp only [hre, sum_const, card_univ, nsmul_eq_mul]
  rw [NumberField.Embeddings.card K ℂ, h4, div_eq_iff hd.ne']
  ring

theorem cor_example_rank_height {x : K} (hx : x ^ 2 = 2) :
    (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).rank = 1 ∧
      graphHeight (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K) = Real.log 2 :=
  ⟨rank_example_eq_one x, graphHeight_example_of_sq_eq_two hx⟩

theorem cor_example_rank_height_exists :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (x : K), x ^ 2 = 2 ∧
      (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K).rank = 1 ∧
      graphHeight (!![1, x; 0, 0] : Matrix (Fin 2) (Fin 2) K) = Real.log 2 := by
  obtain ⟨K, _, _, x, hx⟩ := exists_numberField_pow_eq_two 2 two_pos
  exact ⟨K, inferInstance, inferInstance, x, hx, cor_example_rank_height hx⟩

end Example

section Defect

open B0092

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem graphHeight_sub_le_eight (A P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i j, IsIntegral ℤ (P i j)) :
    graphHeight (A - P) ≤ 8 * (graphHeight A - Real.log 2 / 2 * A.rank) +
      ∑ i, ∑ j, meanSqNorm (polarEntry A i j - canonicalEmbedding K (P i j)) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  have hσ : ∀ σ : K →+* ℂ, Real.log ((1 + ((A - P).map σ)ᴴ * (A - P).map σ).det.re) ≤
      2 * Real.log ((1 + (A.map σ - polarFactor (A.map σ))ᴴ *
        (A.map σ - polarFactor (A.map σ))).det.re) +
        2 * frobeniusNormSq (polarFactor (A.map σ) - P.map σ) := by
    intro σ
    have hsplit : (A - P).map σ = (A.map σ - polarFactor (A.map σ)) +
        (polarFactor (A.map σ) - P.map σ) := by
      rw [Matrix.map_sub _ (map_sub σ)]
      abel
    rw [hsplit]
    exact log_re_det_one_add_sum_le _ _
  have hsum := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) => hσ σ
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_frobeniusNormSq_eq] at hsum
  have hdef := defect_bound A
  have hres := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) =>
    re_det_one_add_residual (A.map σ)
  rw [← mul_sum] at hres
  have hfin : finiteHeight (A - P) ≤ finiteHeight A := by
    rw [sub_eq_add_neg]
    exact finiteHeight_add_le A (-P) fun i j => (hP i j).neg
  have hf0 := finiteHeight_nonneg A
  rw [graphHeight_eq, div_le_iff₀ hd]
  nlinarith

end Defect

end P0031Rigidity
