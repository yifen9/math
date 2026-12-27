module

public import P0032.Theorems

@[expose] public section

namespace P0032

open Module B0037 B0037.Statements

noncomputable section

universe u v w w₁ w₂

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

theorem rankOn_mul_eq_of_normRank_eq (M : FinMod.{u, v, w₁} K R) (N : FinMod.{u, v, w₂} K R)
    (hM : 0 < M.dim) (hN : 0 < N.dim) (h : normRank M = normRank N) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (B : Matrix ι κ R) :
    rankOn K M.carrier B * N.dim = rankOn K N.carrier B * M.dim := by
  have h1 := congrFun h (toMat B)
  rw [normRank_toMat, normRank_toMat] at h1
  have hM' : (M.dim : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hN' : (N.dim : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_eq_div_iff hM' hN'] at h1
  exact_mod_cast h1

theorem cor_pow_iso_of_normRank_eq [Fintype K] [FiniteDimensional K R]
    (M : FinMod.{u, v, w₁} K R) (N : FinMod.{u, v, w₂} K R) (hM : 0 < M.dim) (hN : 0 < N.dim)
    (h : normRank M = normRank N) :
    Nonempty ((Fin N.dim → M.carrier) ≃ₗ[R] (Fin M.dim → N.carrier)) := by
  have hdim : finrank K (Fin N.dim → M.carrier) = finrank K (Fin M.dim → N.carrier) := by
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact Nat.mul_comm _ _
  refine iso_of_rank_eq (Module.finBasis K R) hdim fun d _ C => ?_
  rw [rankOn_pow, rankOn_pow, Nat.mul_comm N.dim, Nat.mul_comm M.dim]
  exact rankOn_mul_eq_of_normRank_eq M N hM hN h (homMat (Module.finBasis K R) C)

theorem cor_normRank_eq_of_pow_iso (M N : FinMod.{u, v, w} K R) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (e : (Fin a → M.carrier) ≃ₗ[R] (Fin b → N.carrier)) :
    normRank M = normRank N := by
  have h2 : a * M.dim = b * N.dim := by
    have h := (e.restrictScalars K).finrank_eq
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    exact h
  funext A
  rw [normRank_eq, normRank_eq]
  have h1 := rankOn_congr (K := K) e A.2.2
  rw [rankOn_pow, rankOn_pow] at h1
  rcases Nat.eq_zero_or_pos M.dim with h | h
  · have hN0 : b * N.dim = 0 := by rw [← h2, h, mul_zero]
    have hN : N.dim = 0 := (Nat.mul_eq_zero.mp hN0).resolve_left hb.ne'
    rw [h, hN, Nat.cast_zero, div_zero, div_zero]
  · have hNp : 0 < b * N.dim := by
      rw [← h2]
      exact Nat.mul_pos ha h
    have hN : 0 < N.dim := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hNp
      exact lt_irrefl 0 hNp
    have hM' : (0 : ℝ) < M.dim := by exact_mod_cast h
    have hN' : (0 : ℝ) < N.dim := by exact_mod_cast hN
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have h1' : (a : ℝ) * rankOn K M.carrier A.2.2 = b * rankOn K N.carrier A.2.2 := by
      exact_mod_cast h1
    have h2' : (b : ℝ) * N.dim = a * M.dim := by exact_mod_cast h2.symm
    rw [div_eq_div_iff hM'.ne' hN'.ne']
    have key : (a : ℝ) * b * (rankOn K M.carrier A.2.2 * N.dim) =
        a * b * (rankOn K N.carrier A.2.2 * M.dim) := by
      linear_combination (b * (N.dim : ℝ)) * h1' + (b * (rankOn K N.carrier A.2.2 : ℝ)) * h2'
    exact mul_left_cancel₀ (mul_pos ha' hb').ne' key

theorem cor_normRank_eq_iff [Fintype K] [FiniteDimensional K R] (M N : FinMod.{u, v, w} K R)
    (hM : 0 < M.dim) (hN : 0 < N.dim) :
    normRank M = normRank N ↔
      Nonempty ((Fin N.dim → M.carrier) ≃ₗ[R] (Fin M.dim → N.carrier)) :=
  ⟨cor_pow_iso_of_normRank_eq M N hM hN, fun ⟨e⟩ => cor_normRank_eq_of_pow_iso M N hN hM e⟩

theorem cor_iso_of_normRank_eq [Fintype K] [FiniteDimensional K R]
    (M : FinMod.{u, v, w₁} K R) (N : FinMod.{u, v, w₂} K R) (hdim : M.dim = N.dim)
    (hM : 0 < M.dim) (h : normRank M = normRank N) : Nonempty (M.carrier ≃ₗ[R] N.carrier) := by
  have hN : 0 < N.dim := by
    rw [← hdim]
    exact hM
  refine iso_of_rank_eq (Module.finBasis K R) hdim fun d _ C => ?_
  have h1 := rankOn_mul_eq_of_normRank_eq M N hM hN h (homMat (Module.finBasis K R) C)
  rw [hdim] at h1
  exact Nat.eq_of_mul_eq_mul_right hN h1

end

end P0032
