module

public import P0048.Theorems

@[expose] public section

namespace P0048

open Module Finset LinearMap B0139 B0139.Statements

section Operators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

omit [FiniteDimensional ℂ V] in
theorem commutator_sub_of_isCommuting {U : Fin h → V ≃ₗᵢ[ℂ] V} {Z : V →ₗ[ℂ] V}
    (hZ : IsCommuting U Z) (j : Fin h) (T : V →ₗ[ℂ] V) :
    commutator (U j) (T - Z) = commutator (U j) T := by
  refine LinearMap.ext fun v => ?_
  simp only [B0139.commutator, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, map_sub, hZ j v]
  abel

theorem hilbertSchmidtNormSq_zero :
    hilbertSchmidtNormSq (0 : V →ₗ[ℂ] V) = 0 := by
  simp [hilbertSchmidtNormSq]

theorem cor_gap_iff_orthogonal (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h) (hκ : 0 ≤ κ) :
    HasSpectralGap U κ ↔ ∀ T : V →ₗ[ℂ] V, (∀ X, IsCommuting U X → hilbertSchmidtInner X T = 0) →
      κ * h * hilbertSchmidtNormSq T ≤ ∑ j, hilbertSchmidtNormSq (commutator (U j) T) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  constructor
  · intro hG T hT
    obtain ⟨Z, hZ, hle⟩ := hG T
    have hq : hilbertSchmidtNormSq T ≤ hilbertSchmidtNormSq (T - Z) := by
      rw [hilbertSchmidtNormSq_sub]
      have h0 : hilbertSchmidtInner T Z = 0 := by
        rw [← hilbertSchmidtInner_conj, hT Z hZ, map_zero]
      rw [h0, Complex.zero_re]
      linarith [hilbertSchmidtNormSq_nonneg Z]
    have h1 := (mul_le_mul_of_nonneg_left hq hκ).trans hle
    rw [one_div_mul_eq_div, le_div_iff₀ hh'] at h1
    linarith
  · intro H T
    obtain ⟨Z, hZ⟩ := exists_isCommutantProjection U T
    refine ⟨Z, hZ.commuting, ?_⟩
    have h1 := H (T - Z) hZ.orthogonal
    simp only [commutator_sub_of_isCommuting hZ.commuting] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hh']
    linarith

omit [FiniteDimensional ℂ V] in
theorem conj_sub_eq_commutator_comp (A : V ≃ₗᵢ[ℂ] V) (T : V →ₗ[ℂ] V) :
    A.toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ A.symm.toLinearEquiv.toLinearMap - T =
      commutator A T ∘ₗ A.symm.toLinearEquiv.toLinearMap := by
  refine LinearMap.ext fun v => ?_
  simp [B0139.commutator]

theorem cor_gap_of_displacement (U : Fin h → V ≃ₗᵢ[ℂ] V) (hh : 0 < h) {α : ℝ}
    (hα : ∀ T : V →ₗ[ℂ] V, (∀ X, IsCommuting U X → hilbertSchmidtInner X T = 0) → T ≠ 0 →
      ∃ j, α ^ 2 * hilbertSchmidtNormSq T ≤
        hilbertSchmidtNormSq ((U j).toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ
          (U j).symm.toLinearEquiv.toLinearMap - T)) :
    HasSpectralGap U (α ^ 2 / h) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  refine (cor_gap_iff_orthogonal U hh (by positivity)).2 fun T hT => ?_
  rw [div_mul_cancel₀ _ hh'.ne']
  by_cases hT0 : T = 0
  · rw [hT0, hilbertSchmidtNormSq_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ => hilbertSchmidtNormSq_nonneg _
  · obtain ⟨j, hj⟩ := hα T hT hT0
    rw [conj_sub_eq_commutator_comp, hilbertSchmidtNormSq_comp_isometryEquiv] at hj
    exact hj.trans (Finset.single_le_sum (f := fun j => hilbertSchmidtNormSq (commutator (U j) T))
      (fun _ _ => hilbertSchmidtNormSq_nonneg _) (Finset.mem_univ j))

end Operators

section Matrices

variable {N h : ℕ}

theorem matrixOperator_injective : Function.Injective (matrixOperator (N := N)) := by
  intro A B hAB
  have : Matrix.toLin' A = Matrix.toLin' B := by
    refine LinearMap.ext fun x => ?_
    have := LinearMap.congr_fun hAB ((euclideanEquiv N).symm x)
    simpa [matrixOperator] using congrArg (euclideanEquiv N) this
  exact Matrix.toLin'.injective this

theorem isCommuting_matrixOperator_iff (U : Fin h → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    IsCommuting (unitaryFamily U hU) (matrixOperator Z) ↔ ∀ j, U j * Z = Z * U j := by
  constructor
  · intro hZ j
    apply matrixOperator_injective
    rw [matrixOperator_mul, matrixOperator_mul]
    exact LinearMap.ext fun v => hZ j v
  · intro hZ j v
    have e := congrArg matrixOperator (hZ j)
    rw [matrixOperator_mul, matrixOperator_mul] at e
    exact LinearMap.congr_fun e v

theorem cor_gap_matrix_iff (U : Fin h → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin N) ℂ) (κ : ℝ) :
    (∀ T, ∃ Z, (∀ j, U j * Z = Z * U j) ∧
      κ * frobeniusNormSq (T - Z) ≤ (1 / h) * ∑ j, frobeniusNormSq (U j * T - T * U j)) ↔
    HasSpectralGap (unitaryFamily U hU) κ := by
  constructor
  · intro hG T
    obtain ⟨M, rfl⟩ := matrixOperator_surjective T
    obtain ⟨Z, hZ, hle⟩ := hG M
    refine ⟨matrixOperator Z, (isCommuting_matrixOperator_iff U hU Z).2 hZ, ?_⟩
    rw [← matrixOperator_sub, hilbertSchmidtNormSq_matrixOperator]
    simp only [unitaryFamily_apply, commutator_unitaryIsometry,
      hilbertSchmidtNormSq_matrixOperator]
    exact hle
  · intro hG T
    obtain ⟨Z', hZ', hle⟩ := hG (matrixOperator T)
    obtain ⟨Z, rfl⟩ := matrixOperator_surjective Z'
    refine ⟨Z, (isCommuting_matrixOperator_iff U hU Z).1 hZ', ?_⟩
    rw [← matrixOperator_sub, hilbertSchmidtNormSq_matrixOperator] at hle
    simp only [unitaryFamily_apply, commutator_unitaryIsometry,
      hilbertSchmidtNormSq_matrixOperator] at hle
    exact hle

end Matrices

end P0048
