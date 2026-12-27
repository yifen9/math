module

public import P0032.Theorems
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace P0032

open Module B0037 B0037.Statements Filter Topology

noncomputable section

universe u v w

section MatRank

variable {F L : Type*} [Field F] [Field L]

theorem rank_fromBlocks_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n F) :
    (Matrix.fromBlocks 0 A 0 0 : Matrix (m ⊕ n) (m ⊕ n) F).rank = A.rank := by
  apply le_antisymm
  · have h : (Matrix.fromBlocks 0 A 0 0 : Matrix (m ⊕ n) (m ⊕ n) F) =
        Matrix.fromRows (1 : Matrix m m F) (0 : Matrix n m F) * A *
          Matrix.fromCols (0 : Matrix n m F) (1 : Matrix n n F) := by
      ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
    rw [h]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  · have h : (Matrix.fromBlocks 0 A 0 0 : Matrix (m ⊕ n) (m ⊕ n) F).submatrix Sum.inl Sum.inr =
        A := by
      ext i j
      simp
    have h2 := Matrix.rank_submatrix_le
      (Matrix.fromBlocks 0 A 0 0 : Matrix (m ⊕ n) (m ⊕ n) F) Sum.inl Sum.inr
    rwa [h] at h2

theorem rank_normal (r s : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin s) (Fin s) F)).rank = r := by
  classical
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
    Matrix.rank_diagonal]
  let e : {i : Fin r ⊕ Fin s // Sum.elim (fun _ => (1 : F)) (fun _ => 0) i ≠ 0} ≃ Fin r :=
    { toFun := fun i => match i with
        | ⟨Sum.inl a, _⟩ => a
        | ⟨Sum.inr _, h⟩ => (h rfl).elim
      invFun := fun a => ⟨Sum.inl a, one_ne_zero⟩
      left_inv := by
        rintro ⟨a | b, h⟩
        · rfl
        · exact (h rfl).elim
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin r)

theorem rank_map_square {m : Type*} [Fintype m] [DecidableEq m] (f : F →+* L)
    (M : Matrix m m F) : (M.map f).rank = M.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form M
  have hV0 : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hU0 : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hV1 : IsUnit (V.map f).det := by
    rw [show (V.map f).det = f V.det from (RingHom.map_det f V).symm]
    exact hV0.map f
  have hU1 : IsUnit (U.map f).det := by
    rw [show (U.map f).det = f U.det from (RingHom.map_det f U).symm]
    exact hU0.map f
  have h1 : (M.map f).rank = ((V * M * U).map f).rank := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU1,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hV1]
  have h2 : M.rank = (V * M * U).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU0,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hV0]
  rw [h1, h2, h, ← Matrix.submatrix_map, Matrix.rank_submatrix, Matrix.rank_submatrix,
    Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ f.map_zero, Matrix.map_one _ f.map_zero f.map_one]
  rw [rank_normal, rank_normal]

theorem rank_map_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (f : F →+* L) (A : Matrix m n F) : (A.map f).rank = A.rank := by
  rw [← rank_fromBlocks_zero (A.map f), ← rank_fromBlocks_zero A,
    ← rank_map_square f (Matrix.fromBlocks 0 A 0 0 : Matrix (m ⊕ n) (m ⊕ n) F),
    Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ f.map_zero]

theorem rankOn_self {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ F) :
    rankOn F F M = M.rank := by
  have h : matAct (K := F) F M = M.mulVecLin :=
    LinearMap.ext fun v => funext fun i => by
      rw [matAct_apply]
      rfl
  show finrank F (LinearMap.range (matAct (K := F) F M)) = finrank F (LinearMap.range M.mulVecLin)
  rw [h]

end MatRank

section Prod

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

def prodMod (M N : FinMod.{u, v, w} K R) : FinMod.{u, v, w} K R := ⟨M.carrier × N.carrier⟩

theorem prodMod_dim (M N : FinMod.{u, v, w} K R) : (prodMod M N).dim = M.dim + N.dim :=
  Module.finrank_prod

def prodEquivSub {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (p : Submodule K V) (q : Submodule K W) : (p.prod q) ≃ₗ[K] p × q where
  toFun z := (⟨z.1.1, (Submodule.mem_prod.mp z.2).1⟩, ⟨z.1.2, (Submodule.mem_prod.mp z.2).2⟩)
  invFun z := ⟨(z.1.1, z.2.1), Submodule.mem_prod.mpr ⟨z.1.2, z.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem rankOn_prod {X Y : Type*} [AddCommGroup X] [Module R X] [Module K X]
    [IsScalarTower K R X] [FiniteDimensional K X] [AddCommGroup Y] [Module R Y] [Module K Y]
    [IsScalarTower K R Y] [FiniteDimensional K Y] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ R) : rankOn K (X × Y) A = rankOn K X A + rankOn K Y A := by
  let e : (ι → X × Y) ≃ₗ[K] (ι → X) × (ι → Y) :=
    { toFun := fun v => (fun i => (v i).1, fun i => (v i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : (κ → X × Y) ≃ₗ[K] (κ → X) × (κ → Y) :=
    { toFun := fun v => (fun i => (v i).1, fun i => (v i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcomm : matAct (K := K) (X × Y) A =
      (e.symm : (ι → X) × (ι → Y) →ₗ[K] (ι → X × Y)) ∘ₗ
        (LinearMap.prodMap (matAct (K := K) X A) (matAct (K := K) Y A)) ∘ₗ
          (e' : (κ → X × Y) →ₗ[K] (κ → X) × (κ → Y)) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [matAct_apply]
    refine Prod.ext ?_ ?_
    · show (∑ j, A i j • v j).1 = matAct (K := K) X A (fun j => (v j).1) i
      rw [matAct_apply, Prod.fst_sum]
      rfl
    · show (∑ j, A i j • v j).2 = matAct (K := K) Y A (fun j => (v j).2) i
      rw [matAct_apply, Prod.snd_sum]
      rfl
  have h1 : rankOn K (X × Y) A = finrank K (LinearMap.range
      (LinearMap.prodMap (matAct (K := K) X A) (matAct (K := K) Y A))) := by
    show finrank K (LinearMap.range (matAct (K := K) (X × Y) A)) = _
    rw [hcomm]
    exact finrank_range_equiv_comp_comp _ _ _
  rw [h1, LinearMap.range_prodMap, (prodEquivSub _ _).finrank_eq, Module.finrank_prod]
  rfl

end Prod

section One

variable (K : Type u) [Field K]

def oneMod : FinMod.{u, u, u} K (K × Kr K) :=
  let _ : Module (K × Kr K) K := Module.compHom K (RingHom.fst K (Kr K))
  let _ : IsScalarTower K (K × Kr K) K := ⟨fun c r a => by
    change (c • r).1 * a = c * (r.1 * a)
    rw [Prod.smul_fst, smul_eq_mul, mul_assoc]⟩
  ⟨K⟩

theorem oneMod_dim : finrank K (oneMod K).carrier = 1 :=
  Module.finrank_self K

theorem rankOn_oneMod {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ (K × Kr K)) :
    rankOn K (oneMod K).carrier B = (B.map Prod.fst).rank := by
  let e : (ι → (oneMod K).carrier) ≃ₗ[K] (ι → K) :=
    { toFun := fun v => v
      invFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : (κ → K) ≃ₗ[K] (κ → (oneMod K).carrier) :=
    { toFun := fun v => v
      invFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : (B.map Prod.fst).mulVecLin =
      (e : (ι → (oneMod K).carrier) →ₗ[K] (ι → K)) ∘ₗ matAct (K := K) (oneMod K).carrier B ∘ₗ
        (e' : (κ → K) →ₗ[K] (κ → (oneMod K).carrier)) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    exact (matAct_apply (K := K) (M := (oneMod K).carrier) B (e' v) i).symm
  show finrank K (LinearMap.range (matAct (K := K) (oneMod K).carrier B)) =
    finrank K (LinearMap.range (B.map Prod.fst).mulVecLin)
  rw [h, finrank_range_equiv_comp_comp]

theorem rankT_eq {a b : ℕ} (M : Matrix (Fin (a + 1)) (Fin (b + 1)) (Tf K)) :
    rankT K ⟨a, b, M⟩ = M.rank := by
  show (rankOn (Tf K) (Tf K) M : ℝ) / ((selfMod K).dim : ℝ) = _
  rw [selfMod_dim, Nat.cast_one, div_one, rankOn_self]

end One

section Limit

variable (K : Type u) [Field K] [Fintype K]

def baseMod (i : ℕ) : FinMod.{u, u, u} K (K × Kr K) := kmodR (expMats K (subseq K i))

def seqMod (i : ℕ) : FinMod.{u, u, u} K (K × Kr K) :=
  prodMod (baseMod K i) ((oneMod K).pow (baseMod K i).dim)

theorem baseMod_dim_pos (i : ℕ) : 0 < (baseMod K i).dim := by
  show 0 < (kmodR (expMats K (subseq K i))).dim
  rw [kmodR_dim]
  simp only [nk]
  omega

theorem seqMod_dim (i : ℕ) : (seqMod K i).dim = 2 * (baseMod K i).dim := by
  show (prodMod (baseMod K i) ((oneMod K).pow (baseMod K i).dim)).dim = _
  rw [prodMod_dim]
  show _ + finrank K (Fin (baseMod K i).dim → (oneMod K).carrier) = _
  rw [Module.finrank_pi_fintype]
  simp only [oneMod_dim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  ring

theorem normRank_seqMod (i : ℕ) {a b : ℕ} (B : Matrix (Fin (a + 1)) (Fin (b + 1)) (K × Kr K)) :
    normRank (seqMod K i) ⟨a, b, B⟩ =
      1 / 2 * normRank (baseMod K i) ⟨a, b, B⟩ + 1 / 2 * ((B.map Prod.fst).rank : ℝ) := by
  have hd : (0 : ℝ) < (baseMod K i).dim := by exact_mod_cast baseMod_dim_pos K i
  have hd' : ((baseMod K i).dim : ℝ) ≠ 0 := hd.ne'
  rw [normRank_mk, normRank_mk, seqMod_dim]
  rw [show rankOn K (seqMod K i).carrier B = rankOn K ((baseMod K i).carrier ×
    (Fin (baseMod K i).dim → (oneMod K).carrier)) B from rfl, rankOn_prod, rankOn_pow,
    rankOn_oneMod]
  push_cast
  field_simp

theorem exists_tendsto_rankS :
    ∃ N : ℕ → FinMod.{u, u, u} K (K × Kr K), (∀ i, 0 < (N i).dim) ∧
      ∀ A : Mat (K × Kr K), Tendsto (fun i => normRank (N i) A) atTop
        (𝓝 ((prodRankAlg K).rank (A.map (rho K)))) := by
  refine ⟨seqMod K, fun i => ?_, fun A => ?_⟩
  · rw [seqMod_dim]
    have := baseMod_dim_pos K i
    omega
  · obtain ⟨a, b, B⟩ := A
    have h1 : (prodRankAlg K).rank (Mat.map (rho K) ⟨a, b, B⟩) =
        1 / 2 * ((B.map Prod.fst).rank : ℝ) +
          1 / 2 * rinf K (Mat.map (phi0 K) ⟨a, b, B.map Prod.snd⟩) := by
      show rankS K (Mat.map (rho K) ⟨a, b, B⟩) = _
      rw [rankS_def, mat_map_mk, mat_map_mk, mat_map_mk,
        show (B.map (rho K)).map Prod.fst = (B.map Prod.fst).map (algebraMap K (Tf K)) from rfl,
        show (B.map (rho K)).map Prod.snd = (B.map Prod.snd).map (rho0 K) from rfl,
        rankT_eq, rank_map_eq,
        show rank0 K ⟨a, b, (B.map Prod.snd).map (rho0 K)⟩ =
          rinf K (Mat.map (phi0 K) ⟨a, b, B.map Prod.snd⟩) from rank0_rho0 K ⟨a, b, B.map Prod.snd⟩]
    rw [h1, add_comm (1 / 2 * ((B.map Prod.fst).rank : ℝ))]
    have h3 : Tendsto (fun i => 1 / 2 * normRank (baseMod K i) ⟨a, b, B⟩ +
        1 / 2 * ((B.map Prod.fst).rank : ℝ)) atTop
        (𝓝 (1 / 2 * rinf K (Mat.map (phi0 K) ⟨a, b, B.map Prod.snd⟩) +
          1 / 2 * ((B.map Prod.fst).rank : ℝ))) :=
      ((tendsto_kmodR K B).const_mul (1 / 2)).add_const _
    exact h3.congr fun i => (normRank_seqMod K i B).symm

end Limit

end

end P0032
