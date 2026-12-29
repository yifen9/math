module

public import B0098
public import P0009Marginal.Spectra

public section

namespace P0009Marginal

open Matrix B0098

noncomputable def uMatrix : Matrix B0031.Statements.Pair (Fin 4) ℂ :=
  Matrix.of fun a j => B0031.uvec j a

theorem uMatrix_isometry : uMatrixᴴ * uMatrix = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, uMatrix, Matrix.of_apply]
  exact B0031.uvec_orthonormal j k

theorem sum_const_pair (x : ℝ) :
    ∑ _a : B0031.Statements.Pair, x = ∑ _j : Fin 4, x := by
  simp

theorem marginalAB_eq (z : ℂ) :
    (Matrix.of fun a a' : B0031.Statements.Pair => ∑ c, B0031.dvec z (B0031.Statements.cutAB a c) *
        star (B0031.dvec z (B0031.Statements.cutAB a' c))) =
      uMatrix * diagonal (fun j => ((Complex.normSq (B0031.lam j z) : ℝ) : ℂ)) * uMatrixᴴ := by
  ext a a'
  rw [Matrix.of_apply, rem_spectra_AB, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply]
  simp only [uMatrix, Matrix.of_apply]
  ring

theorem marginalAC_eq (t : ℝ) :
    (Matrix.of fun a a' : B0031.Statements.Pair =>
      ∑ c, B0031.dvec (t * Complex.I) (B0031.Statements.cutAC a c) *
        star (B0031.dvec (t * Complex.I) (B0031.Statements.cutAC a' c))) =
      uMatrix * diagonal (fun j : Fin 4 =>
        ((if j = 0 then B0031.pval t else (1 - B0031.pval t) / 3 : ℝ) : ℂ)) * uMatrixᴴ := by
  ext a a'
  rw [Matrix.of_apply, rem_spectra_AC, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply]
  simp only [uMatrix, Matrix.of_apply]
  ring

theorem spectrum_AB (z : ℂ)
    (hM : (Matrix.of fun a a' : B0031.Statements.Pair =>
      ∑ c, B0031.dvec z (B0031.Statements.cutAB a c) *
        star (B0031.dvec z (B0031.Statements.cutAB a' c))).IsHermitian) (g : ℝ → ℝ) :
    ∑ k, g (hM.eigenvalues k) = ∑ j, g (Complex.normSq (B0031.lam j z)) := by
  have hD := (posSemidef_mul_diagonal_mul_conjTranspose uMatrix
    fun j => Complex.normSq_nonneg (B0031.lam j z)).1
  have key : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ k, f (hM.eigenvalues k) = ∑ j, f (Complex.normSq (B0031.lam j z)) := by
    intro f hf
    rw [sum_eigenvalues_eq_re_trace hM f, cfc_congr_matrix (marginalAB_eq z) hM hD f,
      cfc_isometry uMatrix_isometry _ hD hf, trace_mul_diagonal_mul_conjTranspose uMatrix_isometry]
  have h : ∑ k, (g (hM.eigenvalues k) - g 0) = ∑ j, (g (Complex.normSq (B0031.lam j z)) - g 0) :=
    key (fun x => g x - g 0) (sub_self _)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_const_pair] at h
  linarith

theorem spectrum_AC (t : ℝ)
    (hM : (Matrix.of fun a a' : B0031.Statements.Pair =>
      ∑ c, B0031.dvec (t * Complex.I) (B0031.Statements.cutAC a c) *
        star (B0031.dvec (t * Complex.I) (B0031.Statements.cutAC a' c))).IsHermitian)
    (g : ℝ → ℝ) :
    ∑ k, g (hM.eigenvalues k) = g (B0031.pval t) + 3 * g ((1 - B0031.pval t) / 3) := by
  have hw : ∀ j : Fin 4, 0 ≤ (if j = 0 then B0031.pval t else (1 - B0031.pval t) / 3) :=
    fun j => by
      rw [← B0031.normSq_kap j t]
      exact Complex.normSq_nonneg _
  have hD := (posSemidef_mul_diagonal_mul_conjTranspose uMatrix hw).1
  have key : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ k, f (hM.eigenvalues k) =
      ∑ j : Fin 4, f (if j = 0 then B0031.pval t else (1 - B0031.pval t) / 3) := by
    intro f hf
    rw [sum_eigenvalues_eq_re_trace hM f, cfc_congr_matrix (marginalAC_eq t) hM hD f,
      cfc_isometry uMatrix_isometry _ hD hf, trace_mul_diagonal_mul_conjTranspose uMatrix_isometry]
  have e : ∀ f : ℝ → ℝ,
      ∑ j : Fin 4, f (if j = 0 then B0031.pval t else (1 - B0031.pval t) / 3) =
        f (B0031.pval t) + 3 * f ((1 - B0031.pval t) / 3) := fun f => by
    rw [Fin.sum_univ_four, ite_eq_left rfl, ite_eq_right (show ¬((1 : Fin 4) = 0) by decide),
      ite_eq_right (show ¬((2 : Fin 4) = 0) by decide),
      ite_eq_right (show ¬((3 : Fin 4) = 0) by decide)]
    ring
  have h : ∑ k, (g (hM.eigenvalues k) - g 0) =
      ∑ j : Fin 4, (g (if j = 0 then B0031.pval t else (1 - B0031.pval t) / 3) - g 0) :=
    key (fun x => g x - g 0) (sub_self _)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_const_pair, e g] at h
  linarith

theorem schmidt_AB (z : ℂ) :
    ∃ v : Fin 4 → B0031.Statements.Pair → ℂ,
      (∀ j k, star (v j) ⬝ᵥ v k = if j = k then 1 else 0) ∧
      ∀ a c, B0031.dvec z (B0031.Statements.cutAB a c) =
        ∑ j, ((‖B0031.lam j z‖ : ℝ) : ℂ) * B0031.uvec j a * v j c := by
  obtain ⟨ph, hph⟩ : ∃ ph : Fin 4 → ℂ, ph = fun j =>
      if B0031.lam j z = 0 then 1 else B0031.lam j z / ((‖B0031.lam j z‖ : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hmul : ∀ j, ((‖B0031.lam j z‖ : ℝ) : ℂ) * ph j = B0031.lam j z := fun j => by
    rw [hph]
    dsimp only
    by_cases h : B0031.lam j z = 0
    · rw [ite_eq_left h, h, norm_zero, Complex.ofReal_zero, zero_mul]
    · rw [ite_eq_right h]
      have hn : ((‖B0031.lam j z‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hn]
  have hnorm : ∀ j, star (ph j) * ph j = 1 := fun j => by
    rw [hph]
    dsimp only
    by_cases h : B0031.lam j z = 0
    · rw [ite_eq_left h, star_one, one_mul]
    · rw [ite_eq_right h]
      have hn : ‖B0031.lam j z‖ ≠ 0 := norm_ne_zero_iff.mpr h
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_div, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, sq, div_self (mul_ne_zero hn hn), Complex.ofReal_one]
  refine ⟨fun j => ph j • B0031.vvec j, fun j k => ?_, fun a c => ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, B0098.vvec_orthonormal, smul_eq_mul,
      smul_eq_mul]
    by_cases h : j = k
    · subst h
      rw [ite_eq_left rfl, mul_one, hnorm]
    · rw [ite_eq_right h, mul_zero, mul_zero]
  · rw [B0031.dvec_cutAB]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← hmul j]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end P0009Marginal
