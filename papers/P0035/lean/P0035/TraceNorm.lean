module

public import P0035.Theorems

@[expose] public section

namespace P0035

open Finset Matrix B0088

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def traceNorm (A : Matrix ι ι ℝ) : ℝ :=
  if h : A.IsHermitian then ∑ j, |h.eigenvalues j| else 0

theorem traceNorm_eq {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    traceNorm A = ∑ j, |h.eigenvalues j| := by
  simp only [traceNorm, h, ↓reduceDIte]

theorem isSelfAdjointContraction_of_unitary {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.unitaryGroup ι ℝ) {t : ι → ℝ} (ht : ∀ k, t k ^ 2 = 1) :
    IsSelfAdjointContraction (Matrix.of fun a b => ∑ k, t k * (U a k * U b k)) := by
  refine ⟨fun a b => ?_, fun v => ?_⟩
  · simp only [of_apply]
    exact sum_congr rfl fun k _ => by ring
  · have e1 : ∀ a, ∑ b, (Matrix.of fun a b => ∑ k, t k * (U a k * U b k)) a b * v b =
        ∑ k, U a k * (t k * ∑ b, U b k * v b) := by
      intro a
      simp only [of_apply, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun b _ => by ring
    have e2 : ∀ y : ι → ℝ, ∑ a, (∑ k, U a k * y k) ^ 2 = ∑ k, y k ^ 2 := by
      intro y
      calc ∑ a, (∑ k, U a k * y k) ^ 2 = ∑ a, ∑ k, ∑ l, y k * y l * (U a k * U a l) := by
            refine sum_congr rfl fun a _ => ?_
            rw [sq, sum_mul_sum]
            exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
        _ = ∑ k, ∑ l, y k * y l * ∑ a, U a k * U a l := by
            rw [sum_comm]
            refine sum_congr rfl fun k _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun l _ => by rw [mul_sum]
        _ = ∑ k, y k ^ 2 := by
            refine sum_congr rfl fun k _ => ?_
            simp only [sum_mul_col_of_mem_unitaryGroup hU, mul_ite, mul_one, mul_zero,
              sum_ite_eq, mem_univ, ↓reduceIte]
            ring
    simp only [e1]
    rw [e2 (fun k => t k * ∑ b, U b k * v b)]
    refine le_of_eq ?_
    calc ∑ k, (t k * ∑ b, U b k * v b) ^ 2 = ∑ k, (∑ b, U b k * v b) ^ 2 :=
          sum_congr rfl fun k _ => by rw [mul_pow, ht, one_mul]
      _ = ∑ a, v a ^ 2 := sum_sq_sum_mul_of_mem_unitaryGroup hU v

theorem trace_mul_eq_sum_abs {D U : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ)
    {l t : ι → ℝ} (hsym : ∀ a b, D a b = D b a) (hD : ∀ k a, ∑ c, D a c * U c k = l k * U a k)
    (ht : ∀ k, t k * l k = |l k|) :
    trace ((Matrix.of fun a b => ∑ k, t k * (U a k * U b k)) * D) = ∑ k, |l k| := by
  calc trace ((Matrix.of fun a b => ∑ k, t k * (U a k * U b k)) * D)
      = ∑ a, ∑ b, (∑ k, t k * (U a k * U b k)) * D b a := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, of_apply]
    _ = ∑ a, ∑ k, ∑ b, t k * (U a k * (D a b * U b k)) := by
        refine sum_congr rfl fun a _ => ?_
        simp only [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun b _ => ?_
        rw [hsym b a]
        ring
    _ = ∑ k, ∑ a, ∑ b, t k * (U a k * (D a b * U b k)) := sum_comm
    _ = ∑ k, t k * ∑ a, U a k * ∑ b, D a b * U b k := by
        simp only [mul_sum]
    _ = ∑ k, t k * (l k * ∑ a, U a k * U a k) := by
        refine sum_congr rfl fun k _ => ?_
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by rw [hD k a]; ring
    _ = ∑ k, |l k| := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_mul_col_of_mem_unitaryGroup hU, ite_eq_left rfl, mul_one, ht k]

theorem cor_trace_norm {P Q : Matrix ι ι ℝ} (hP : IsDensityMatrix P) (hQ : IsDensityMatrix Q) :
    traceNorm (P - Q) ^ 2 / 16 ≤
      vonNeumannEntropy ((2⁻¹ : ℝ) • P + (2⁻¹ : ℝ) • Q) - 2⁻¹ * vonNeumannEntropy P -
        2⁻¹ * vonNeumannEntropy Q := by
  have hD : (P - Q).IsHermitian := hP.1.1.sub hQ.1.1
  have hU := mem_unitaryGroup_eigenvectorUnitary hD
  have ht2 : ∀ k, (if 0 ≤ hD.eigenvalues k then (1 : ℝ) else -1) ^ 2 = 1 := fun k => by
    split_ifs <;> norm_num
  have hta : ∀ k, (if 0 ≤ hD.eigenvalues k then (1 : ℝ) else -1) * hD.eigenvalues k =
      |hD.eigenvalues k| := fun k => by
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]
      ring
  have hsym : ∀ a b, (P - Q) a b = (P - Q) b a := fun a b => by
    have h := hD.apply a b
    simpa using h.symm
  have htr := trace_mul_eq_sum_abs hU hsym (sum_mul_eigenvector hD) hta
  rw [traceNorm_eq hD, ← htr]
  exact entropy_midpoint_ge hP hQ (isSelfAdjointContraction_of_unitary hU ht2)

end P0035
