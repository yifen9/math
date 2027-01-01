module

public import P0073.Theorems

@[expose] public noncomputable section

namespace P0073

open B0194 B0194.Statements Filter Topology Module
open scoped Matrix

universe u

section Transpose

variable {E : Type*} [DivisionRing E]

theorem transpose_op_mul {ι κ μ : Type*} [Fintype κ] (X : Matrix ι κ E) (Y : Matrix κ μ E) :
    (X * Y)ᵀ.map MulOpposite.op = Yᵀ.map MulOpposite.op * Xᵀ.map MulOpposite.op := by
  ext i j
  simp [Matrix.mul_apply, Finset.op_sum]

theorem transpose_op_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι E)ᵀ.map MulOpposite.op = 1 := by
  rw [Matrix.transpose_one]
  exact Matrix.map_one _ MulOpposite.op_zero MulOpposite.op_one

theorem rowRank_le_card {ι κ : Type*} [Fintype κ] (M : Matrix ι κ E) :
    rowRank M ≤ Fintype.card κ :=
  (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card E).le

theorem rowRank_transpose_op_fin {m n : ℕ} (M : Mat E m n) :
    rowRank (Mᵀ.map MulOpposite.op) = rowRank M := by
  obtain ⟨B, C, D, F, hBC, hDB, hCF⟩ := exists_rowRank_factorization M
  have hM : Mᵀ.map MulOpposite.op = Cᵀ.map MulOpposite.op * Bᵀ.map MulOpposite.op := by
    rw [← transpose_op_mul, hBC]
  have h1 : Fᵀ.map MulOpposite.op * Cᵀ.map MulOpposite.op = 1 := by
    rw [← transpose_op_mul, hCF, transpose_op_one]
  have h2 : Bᵀ.map MulOpposite.op * Dᵀ.map MulOpposite.op = 1 := by
    rw [← transpose_op_mul, hDB, transpose_op_one]
  apply le_antisymm
  · rw [hM]
    exact (rowRank_mul_le _ _).1.trans ((rowRank_le_card _).trans (Fintype.card_fin _).le)
  · have h3 : Fᵀ.map MulOpposite.op * (Mᵀ.map MulOpposite.op * Dᵀ.map MulOpposite.op) = 1 := by
      rw [hM, Matrix.mul_assoc, h2, Matrix.mul_one, h1]
    have h4 := (rowRank_mul_le (Fᵀ.map MulOpposite.op)
      (Mᵀ.map MulOpposite.op * Dᵀ.map MulOpposite.op)).2
    rw [h3, rowRank_one, Fintype.card_fin] at h4
    exact h4.trans (rowRank_mul_le _ _).1

theorem rowRank_transpose_op {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ E) :
    rowRank (Mᵀ.map MulOpposite.op) = rowRank M := by
  have h := rowRank_transpose_op_fin
    (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
  have he : (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)ᵀ.map
      MulOpposite.op = (Mᵀ.map MulOpposite.op).submatrix (Fintype.equivFin κ).symm
        (Fintype.equivFin ι).symm := rfl
  rw [he, rowRank_submatrix_equiv, rowRank_submatrix_equiv] at h
  exact h

end Transpose

section RightModules

variable {E : Type*} [DivisionRing E]

def rightMap {ι κ : Type*} [Fintype κ] (M : Matrix ι κ E) : (κ → E) →ₗ[Eᵐᵒᵖ] (ι → E) where
  toFun v := M *ᵥ v
  map_add' := Matrix.mulVec_add M
  map_smul' c v := by
    ext i
    simp [Matrix.mulVec, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]

def opEquiv (κ E : Type*) [DivisionRing E] : (κ → E) ≃ₗ[Eᵐᵒᵖ] (κ → Eᵐᵒᵖ) where
  toFun v j := MulOpposite.op (v j)
  invFun w j := (w j).unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by
    ext j
    simp
  map_smul' c v := by
    ext j
    simp [MulOpposite.smul_eq_mul_unop]

theorem opEquiv_mulVec {ι κ : Type*} [Fintype κ] (M : Matrix ι κ E) (v : κ → E) :
    opEquiv ι E (M *ᵥ v) = opEquiv κ E v ᵥ* Mᵀ.map MulOpposite.op := by
  ext i
  change MulOpposite.op ((M *ᵥ v) i) =
    ∑ j, MulOpposite.op (v j) * (Mᵀ.map MulOpposite.op) j i
  simp [Matrix.mulVec, dotProduct, Finset.op_sum]

theorem finrank_range_rightMap {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ E) :
    finrank Eᵐᵒᵖ (LinearMap.range (rightMap M)) = rowRank M := by
  have he : rightMap M = (opEquiv ι E).symm.toLinearMap ∘ₗ
      (Mᵀ.map MulOpposite.op).vecMulLinear ∘ₗ (opEquiv κ E).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply (opEquiv ι E).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Matrix.vecMulLinear_apply]
    exact opEquiv_mulVec M v
  rw [he, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq, ← rowRank_eq_range, rowRank_transpose_op]

theorem finrank_ker_rightMap {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ E) :
    finrank Eᵐᵒᵖ (LinearMap.ker (rightMap M)) + rowRank M = Fintype.card κ := by
  have := LinearEquiv.finiteDimensional (opEquiv κ E).symm
  have h := LinearMap.finrank_range_add_finrank_ker (rightMap M)
  rw [finrank_range_rightMap, (opEquiv κ E).finrank_eq, Module.finrank_fintype_fun_eq_card] at h
  omega

abbrev rightHomology {ι κ μ : Type*} [Fintype κ] [Fintype μ] (M : Matrix ι κ E)
    (N : Matrix κ μ E) : Type _ :=
  LinearMap.ker (rightMap M) ⧸
    (LinearMap.range (rightMap N)).comap (LinearMap.ker (rightMap M)).subtype

theorem finrank_rightHomology {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (M : Matrix ι κ E) (N : Matrix κ μ E) (h : M * N = 0) :
    finrank Eᵐᵒᵖ (rightHomology M N) + rowRank N + rowRank M = Fintype.card κ := by
  unfold rightHomology
  have := LinearEquiv.finiteDimensional (opEquiv κ E).symm
  have hle : LinearMap.range (rightMap N) ≤ LinearMap.ker (rightMap M) := by
    rintro _ ⟨v, rfl⟩
    change M *ᵥ (N *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (rightMap N)).comap (LinearMap.ker (rightMap M)).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_range_rightMap] at hq
  have hk := finrank_ker_rightMap M
  omega

end RightModules

section Regular

variable {E Q : Type*} [DivisionRing E] [Group Q]

def regularArray {m n : ℕ} (A : Mat (MonoidAlgebra E Q) m n) :
    Matrix (Fin m × Q) (Fin n × Q) E :=
  fun p q => (A p.1 q.1).coeff (p.2 * q.2⁻¹)

def leftArray {m n : ℕ} (A : Mat (MonoidAlgebra E Q) m n) :
    Matrix (Fin m × Q) (Fin n × Q) E :=
  fun p q => (A p.1 q.1).coeff (p.2⁻¹ * q.2)

theorem regularRank_eq [Fintype Q] {m n : ℕ} (A : Mat (MonoidAlgebra E Q) m n) :
    regularRank A = (rowRank (regularArray A) : ℝ) / Fintype.card Q := rfl

theorem regularArray_mul [Fintype Q] {m n l : ℕ} (X : Mat (MonoidAlgebra E Q) m n)
    (Y : Mat (MonoidAlgebra E Q) n l) :
    regularArray (X * Y) = regularArray X * regularArray Y := by
  ext p q
  rw [Matrix.mul_apply (M := regularArray X) (N := regularArray Y), Fintype.sum_prod_type]
  change regularRepresentation E Q ((X * Y) p.1 q.1) p.2 q.2 =
    ∑ j, ∑ c, regularRepresentation E Q (X p.1 j) p.2 c * regularRepresentation E Q (Y j q.1) c q.2
  rw [Matrix.mul_apply (M := X) (N := Y), map_sum, Matrix.sum_apply]
  simp only [map_mul, Matrix.mul_apply]

theorem rowRank_leftArray [Fintype Q] {m n : ℕ} (A : Mat (MonoidAlgebra E Q) m n) :
    finrank E (LinearMap.range (leftArray A).vecMulLinear) = rowRank (regularArray A) := by
  have he : leftArray A = (regularArray A).submatrix
      ((Equiv.refl (Fin m)).prodCongr (Equiv.inv Q))
      ((Equiv.refl (Fin n)).prodCongr (Equiv.inv Q)) := by
    ext p q
    simp [leftArray, regularArray]
  rw [← rowRank_eq_range, he, rowRank_submatrix_equiv]

end Regular

theorem cor_nullity (G E I : Type u) [Group G] [DivisionRing E] (l : Filter I) [l.NeBot]
    (P : FiniteQuotientFamily G I) (h : P.Growing l) (D : Type u) [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D) (hφ : IsHughesFree E G D φ) {m n : ℕ}
    (A : Mat (MonoidAlgebra E G) m n) :
    Tendsto (fun i => (finrank Eᵐᵒᵖ (LinearMap.ker (rightMap
        (regularArray (A.map (MonoidAlgebra.mapDomain (P.π i)))))) : ℝ) /
        Fintype.card (P.Q i)) l (𝓝 ((n : ℝ) - rowRank (A.map φ))) := by
  refine (tendsto_const_nhds.sub ((thm_A G E I l P h).2.2 D φ hφ m n A)).congr fun i => ?_
  have hk := finrank_ker_rightMap (regularArray (A.map (MonoidAlgebra.mapDomain (P.π i))))
  rw [Fintype.card_prod, Fintype.card_fin] at hk
  have hq : (0 : ℝ) < Fintype.card (P.Q i) := by exact_mod_cast Fintype.card_pos
  have hk' : (finrank Eᵐᵒᵖ (LinearMap.ker (rightMap
      (regularArray (A.map (MonoidAlgebra.mapDomain (P.π i)))))) : ℝ) +
      (rowRank (regularArray (A.map (MonoidAlgebra.mapDomain (P.π i)))) : ℝ) =
      n * Fintype.card (P.Q i) := by exact_mod_cast hk
  rw [regularRank_eq, eq_div_iff hq.ne', sub_mul, div_mul_cancel₀ _ hq.ne']
  linarith

theorem cor_homology (G E I : Type u) [Group G] [DivisionRing E] (l : Filter I) [l.NeBot]
    (P : FiniteQuotientFamily G I) (h : P.Growing l) (D : Type u) [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D) (hφ : IsHughesFree E G D φ) {m n s : ℕ}
    (A : Mat (MonoidAlgebra E G) m n) (B : Mat (MonoidAlgebra E G) n s) (hAB : A * B = 0) :
    Tendsto (fun i => (finrank Eᵐᵒᵖ (rightHomology
        (regularArray (A.map (MonoidAlgebra.mapDomain (P.π i))))
        (regularArray (B.map (MonoidAlgebra.mapDomain (P.π i))))) : ℝ) /
        Fintype.card (P.Q i)) l
      (𝓝 ((n : ℝ) - rowRank (A.map φ) - rowRank (B.map φ))) := by
  have hc := (thm_A G E I l P h).2.2 D φ hφ
  refine ((tendsto_const_nhds.sub (hc m n A)).sub (hc n s B)).congr fun i => ?_
  have hm : regularArray (A.map (MonoidAlgebra.mapDomain (P.π i))) *
      regularArray (B.map (MonoidAlgebra.mapDomain (P.π i))) = 0 := by
    rw [← regularArray_mul]
    have he : A.map (MonoidAlgebra.mapDomain (P.π i)) * B.map (MonoidAlgebra.mapDomain (P.π i)) =
        (A * B).map (MonoidAlgebra.mapDomainRingHom E (P.π i)) :=
      (Matrix.map_mul (f := MonoidAlgebra.mapDomainRingHom E (P.π i))).symm
    rw [he, hAB, Matrix.map_zero _ (map_zero _)]
    ext p q
    simp [regularArray]
  have hk := finrank_rightHomology _ _ hm
  rw [Fintype.card_prod, Fintype.card_fin] at hk
  have hq : (0 : ℝ) < Fintype.card (P.Q i) := by exact_mod_cast Fintype.card_pos
  have hk' : (finrank Eᵐᵒᵖ (rightHomology
      (regularArray (A.map (MonoidAlgebra.mapDomain (P.π i))))
      (regularArray (B.map (MonoidAlgebra.mapDomain (P.π i))))) : ℝ) +
      (rowRank (regularArray (B.map (MonoidAlgebra.mapDomain (P.π i)))) : ℝ) +
      (rowRank (regularArray (A.map (MonoidAlgebra.mapDomain (P.π i)))) : ℝ) =
      n * Fintype.card (P.Q i) := by exact_mod_cast hk
  rw [regularRank_eq, regularRank_eq, eq_div_iff hq.ne', sub_mul, sub_mul,
    div_mul_cancel₀ _ hq.ne', div_mul_cancel₀ _ hq.ne']
  linarith

theorem cor_row_convention (G E I : Type u) [Group G] [DivisionRing E] (l : Filter I)
    [l.NeBot] (P : FiniteQuotientFamily G I) (h : P.Growing l) (D : Type u) [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D) (hφ : IsHughesFree E G D φ) {m n : ℕ}
    (A : Mat (MonoidAlgebra E G) m n) :
    Tendsto (fun i => (finrank E (LinearMap.range
        (leftArray (A.map (MonoidAlgebra.mapDomain (P.π i)))).vecMulLinear) : ℝ) /
        Fintype.card (P.Q i)) l (𝓝 (rowRank (A.map φ) : ℝ)) := by
  refine ((thm_A G E I l P h).2.2 D φ hφ m n A).congr fun i => ?_
  rw [rowRank_leftArray]
  rfl

end P0073
