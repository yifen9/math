module

public import B0043.Verify

@[expose] public section

namespace P0005Rates

open B0021.Statements

universe u v w

theorem thm_pairs : B0043.Statements.RatePairMerging.{u, v, w} := B0043.R0097

theorem thm_fourcopies : B0043.Statements.FourPartyCopies.{u, v} := B0043.R0098

theorem cor_threecopies : B0043.Statements.RateFlattening.{u, v, w} := B0043.R0099

theorem cor_floor : ∀ (K : Type v) [Field K] (I : Type u) [Fintype I] (S T : Tensor I K),
    (∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) →
      1 / 6 ≤ conversionRate S T ∧ 1 / 6 ≤ conversionRate T S := by
  intro K _ I _ S T h
  obtain ⟨hc, -⟩ := B0043.R0098 K I S T h
  refine ⟨?_, ?_⟩
  · have h6 := B0043.one_div_le_conversionRate (p := 4) (S := S) (T := T) 6 2 (by norm_num)
      fun n hn => (hc n hn).1
    exact_mod_cast h6
  · have h6 := B0043.one_div_le_conversionRate (p := 4) (S := T) (T := S) 6 2 (by norm_num)
      fun n hn => (hc n hn).2
    exact_mod_cast h6

theorem four_defs {K I J : Type*} [CommSemiring K] [Fintype I] (S : Tensor I K) (T : Tensor J K)
    (m : ℕ) :
    (B0043.Statements.Restricts (p := 4) S T ↔ Restricts S T) ∧
      B0043.Statements.tensorPower (p := 4) S m = tensorPower S m ∧
      B0043.Statements.conversionRate (p := 4) S T = conversionRate S T :=
  ⟨Iff.rfl, rfl, rfl⟩

def flattenSet {K ι : Type*} (S : Tensor ι K) (P : Finset (Fin 4)) :
    Matrix ({j // j ∈ P} → ι) ({j // j ∉ P} → ι) K :=
  Matrix.of fun a b => S ((Equiv.piEquivPiSubtypeProd (· ∈ P) fun _ => ι).symm (a, b))

open Matrix in
theorem rank_flattenSet_le_of_restricts {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    {S : Tensor ι K} {T : Tensor κ K} (h : Restricts S T) (P : Finset (Fin 4)) :
    (flattenSet T P).rank ≤ (flattenSet S P).rank := by
  obtain ⟨A, hA⟩ := h
  let L : Matrix ({j // j ∈ P} → κ) ({j // j ∈ P} → ι) K :=
    Matrix.of fun a a' => ∏ j, A j.1 (a j) (a' j)
  let R : Matrix ({j // j ∉ P} → κ) ({j // j ∉ P} → ι) K :=
    Matrix.of fun b b' => ∏ j, A j.1 (b j) (b' j)
  have key : flattenSet T P = L * flattenSet S P * Rᵀ := by
    ext a b
    simp only [flattenSet, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, L, R]
    rw [hA, ← (Equiv.piEquivPiSubtypeProd (· ∈ P) fun _ => ι).symm.sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [← (Equiv.sumCompl (· ∈ P)).prod_comp, Fintype.prod_sum_type]
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr,
      Equiv.piEquivPiSubtypeProd_symm_apply, Finset.coe_mem,
      fun j : {j // j ∉ P} => j.2, dite_true, dite_false, Subtype.coe_eta]
    ring
  rw [key]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_flattenSet_tensorPower {K ι : Type*} [Field K] [Fintype ι] (S : Tensor ι K)
    (P : Finset (Fin 4)) (m : ℕ) :
    (flattenSet (tensorPower S m) P).rank = (flattenSet S P).rank ^ m := by
  have key : flattenSet (tensorPower S m) P =
      (B0028.parallel (flattenSet S P) m).submatrix
        (Equiv.piComm fun (_ : {j // j ∈ P}) (_ : Fin m) => ι)
        (Equiv.piComm fun (_ : {j // j ∉ P}) (_ : Fin m) => ι) := by
    ext a b
    simp only [flattenSet, B0028.parallel, tensorPower, Matrix.of_apply, Matrix.submatrix_apply]
    refine Finset.prod_congr rfl fun k _ => congrArg S (funext fun i => ?_)
    by_cases hi : i ∈ P <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, Equiv.piComm]
  rw [key, Matrix.rank_submatrix, B0028.parallel_rank]

end P0005Rates
