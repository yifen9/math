module

public import P0073.Homology

@[expose] public noncomputable section

namespace P0073

open B0194 B0194.Statements Filter Topology
open scoped Matrix

universe u

section Models

variable {G : Type u} {k D : Type*} [Group G] [Field k] [DivisionRing D]

theorem cor_exact_representation (φ : MonoidAlgebra k G →+* D) (hl : LocallyIndicable G)
    (hf : IsHughesFree k G D φ) {d : ℕ} (hd : 0 < d) (σ : G → Mat k d d) (h1 : σ 1 = 1)
    (hm : ∀ g h, σ (g * h) = σ g * σ h) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    rowRank (twistedModel φ σ A) = d * rowRank (A.map φ) ∧
      ((∀ (l p : ℕ) (B : Mat (MonoidAlgebra k G) l p), (augRank B : ℝ) ≤ rowRank (B.map φ)) →
        (modelMatrix σ A).rank ≤ d * rowRank (A.map φ)) := by
  have hs : IsMatrixModel (pure () : Ultrafilter Unit) (fun _ => d) (fun _ => σ) := by
    refine ⟨fun _ => hd, fun _ => h1, fun g h => ?_⟩
    simp only [hm, sub_self, Matrix.rank_zero, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  have ht := hf.tendsto_twistedModel φ hl (pure ()) (fun _ => d) (fun _ => σ) hs m n A
  have he : (rowRank (twistedModel φ σ A) : ℝ) / d = rowRank (A.map φ) :=
    tendsto_nhds_unique tendsto_const_nhds ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hE : (rowRank (twistedModel φ σ A) : ℝ) = d * rowRank (A.map φ) := by
    rw [mul_comm]
    exact (div_eq_iff hd'.ne').mp he
  refine ⟨by exact_mod_cast hE, fun ha => ?_⟩
  have h2 : ((modelMatrix σ A).rank : ℝ) ≤ d * rowRank (A.map φ) :=
    (modelMatrix_rank_le (A := A) φ ha σ).trans hE.le
  exact_mod_cast h2

theorem cor_filter_models {I : Type*} (φ : MonoidAlgebra k G →+* D) (hl : LocallyIndicable G)
    (hf : IsHughesFree k G D φ) (l : Filter I) (d : I → ℕ)
    (σ : ∀ i, G → Mat k (d i) (d i)) (hd : ∀ i, 0 < d i) (h1 : ∀ i, σ i 1 = 1)
    (hm : ∀ g h : G,
      Tendsto (fun i => ((σ i (g * h) - σ i g * σ i h).rank : ℝ) / d i) l (𝓝 0))
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / d i) l
        (𝓝 (rowRank (A.map φ) : ℝ)) ∧
      ((∀ (l' p : ℕ) (B : Mat (MonoidAlgebra k G) l' p),
          (augRank B : ℝ) ≤ rowRank (B.map φ)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
          ((modelMatrix (σ i) A).rank : ℝ) / d i < rowRank (A.map φ) + ε) := by
  have ht : Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / d i) l
      (𝓝 (rowRank (A.map φ) : ℝ)) := by
    rw [Filter.tendsto_iff_ultrafilter]
    intro ω hω
    exact hf.tendsto_twistedModel φ hl ω d σ ⟨hd, h1, fun g h => (hm g h).mono_left hω⟩ m n A
  refine ⟨ht, fun ha ε hε => ?_⟩
  filter_upwards [(tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)] with i hi
  have h2 := modelMatrix_rank_le (A := A) φ ha (σ i)
  have h3 : ((modelMatrix (σ i) A).rank : ℝ) / d i ≤
      (rowRank (twistedModel φ (σ i) A) : ℝ) / d i := by
    gcongr
  exact h3.trans_lt hi

end Models

section Permutation

variable {Q : Type*} [Group Q] [Fintype Q]

theorem regularRepresentation_apply {E : Type*} [DivisionRing E] (x : MonoidAlgebra E Q)
    (a b : Q) : regularRepresentation E Q x a b = x.coeff (a * b⁻¹) := rfl

def permModel {G : Type*} [Group G] (k : Type*) [Field k] (π : G →* Q) (g : G) :
    Mat k (Fintype.card Q) (Fintype.card Q) :=
  (regularRepresentation k Q (MonoidAlgebra.single (π g) 1)).submatrix
    (Fintype.equivFin Q).symm (Fintype.equivFin Q).symm

theorem permModel_one {G : Type*} [Group G] (k : Type*) [Field k] (π : G →* Q) :
    permModel k π 1 = 1 := by
  classical
  unfold permModel
  rw [map_one, ← MonoidAlgebra.one_def, map_one, Matrix.submatrix_one_equiv]

theorem permModel_mul {G : Type*} [Group G] (k : Type*) [Field k] (π : G →* Q) (g h : G) :
    permModel k π (g * h) = permModel k π g * permModel k π h := by
  unfold permModel
  rw [Matrix.submatrix_mul_equiv, ← map_mul, MonoidAlgebra.single_mul_single, one_mul, map_mul]

theorem modelMatrix_permModel {G : Type*} [Group G] (k : Type*) [Field k] (π : G →* Q) {m n : ℕ}
    (A : Mat (MonoidAlgebra k G) m n) :
    modelMatrix (permModel k π) A = (regularArray (A.map (MonoidAlgebra.mapDomain π))).submatrix
      ((Equiv.refl (Fin m)).prodCongr (Fintype.equivFin Q).symm)
      ((Equiv.refl (Fin n)).prodCongr (Fintype.equivFin Q).symm) := by
  classical
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [modelMatrix, regularArray, Matrix.submatrix_apply, Matrix.map_apply,
    coeff_mapDomain_eq_sum, Finsupp.sum, permModel, regularRepresentation_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp_all

end Permutation

theorem cor_permutation_test {G : Type u} {k D : Type*} [Group G] [Field k] [DivisionRing D]
    {Q : Type*} [Group Q] [Fintype Q] (φ : MonoidAlgebra k G →+* D) (hl : LocallyIndicable G)
    (hf : IsHughesFree k G D φ) (π : G →* Q) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    rowRank (twistedModel φ (permModel k π) A) = Fintype.card Q * rowRank (A.map φ) ∧
      ((∀ (l p : ℕ) (B : Mat (MonoidAlgebra k G) l p), (augRank B : ℝ) ≤ rowRank (B.map φ)) →
        regularRank (A.map (MonoidAlgebra.mapDomain π)) ≤ rowRank (A.map φ)) := by
  obtain ⟨h1, h2⟩ := cor_exact_representation φ hl hf Fintype.card_pos (permModel k π)
    (permModel_one k π) (permModel_mul k π) A
  refine ⟨h1, fun ha => ?_⟩
  have h3 := h2 ha
  rw [modelMatrix_permModel, Matrix.rank_submatrix, Matrix.rank_eq_finrank_span_row] at h3
  change rowRank (regularArray (A.map (MonoidAlgebra.mapDomain π))) ≤ _ at h3
  have hq : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have h4 : (rowRank (regularArray (A.map (MonoidAlgebra.mapDomain π))) : ℝ) ≤
      Fintype.card Q * rowRank (A.map φ) := by exact_mod_cast h3
  rw [regularRank_eq, div_le_iff₀ hq]
  linarith

end P0073
