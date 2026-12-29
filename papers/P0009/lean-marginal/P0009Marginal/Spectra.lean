module

public import B0098

public section

namespace P0009Marginal

open Matrix Complex

theorem vvec_mul_star_sum (j k : Fin 4) :
    ∑ c, B0031.vvec j c * star (B0031.vvec k c) = if j = k then 1 else 0 := by
  have h := B0098.vvec_orthonormal k j
  have e : ∑ c, B0031.vvec j c * star (B0031.vvec k c) =
      star (B0031.vvec k) ⬝ᵥ B0031.vvec j :=
    Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [e, h]
  by_cases hjk : j = k
  · rw [ite_eq_left hjk.symm, ite_eq_left hjk]
  · rw [ite_eq_right (Ne.symm hjk), ite_eq_right hjk]

theorem rem_spectra_AB (z : ℂ) (a a' : B0031.Statements.Pair) :
    ∑ c, B0031.dvec z (B0031.Statements.cutAB a c) *
        star (B0031.dvec z (B0031.Statements.cutAB a' c)) =
      ∑ j, (Complex.normSq (B0031.lam j z) : ℂ) * (B0031.uvec j a * star (B0031.uvec j a')) := by
  have hs : ∀ b c : B0031.Statements.Pair, B0031.dvec z (B0031.Statements.cutAB b c) =
      ∑ j, B0031.lam j z * B0031.uvec j b * B0031.vvec j c :=
    fun b c => B0031.dvec_cutAB z b c
  simp only [hs]
  rw [B0098.sum_mul_star_sum_of_orthonormal (fun j => B0031.lam j z * B0031.uvec j a)
    (fun j => B0031.lam j z * B0031.uvec j a') (fun j => B0031.vvec j) vvec_mul_star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', show B0031.lam j z * B0031.uvec j a * (star (B0031.lam j z) *
      star (B0031.uvec j a')) = (B0031.lam j z * star (B0031.lam j z)) *
      (B0031.uvec j a * star (B0031.uvec j a')) by ring, Complex.star_def, Complex.mul_conj]

theorem rem_spectra_AC (t : ℝ) (a a' : B0031.Statements.Pair) :
    ∑ c, B0031.dvec (t * I) (B0031.Statements.cutAC a c) *
        star (B0031.dvec (t * I) (B0031.Statements.cutAC a' c)) =
      ∑ j, ((if j = 0 then B0031.pval t else (1 - B0031.pval t) / 3 : ℝ) : ℂ) *
        (B0031.uvec j a * star (B0031.uvec j a')) := by
  have hs : ∀ b c : B0031.Statements.Pair, B0031.dvec (t * I) (B0031.Statements.cutAC b c) =
      ∑ j, B0031.kap j t * B0031.uvec j b * B0031.vvec j c :=
    fun b c => B0031.dvec_cutAC t b c
  simp only [hs]
  rw [B0098.sum_mul_star_sum_of_orthonormal (fun j => B0031.kap j t * B0031.uvec j a)
    (fun j => B0031.kap j t * B0031.uvec j a') (fun j => B0031.vvec j) vvec_mul_star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', show B0031.kap j t * B0031.uvec j a * (star (B0031.kap j t) *
      star (B0031.uvec j a')) = (B0031.kap j t * star (B0031.kap j t)) *
      (B0031.uvec j a * star (B0031.uvec j a')) by ring, Complex.star_def, Complex.mul_conj,
    B0031.normSq_kap]

end P0009Marginal
