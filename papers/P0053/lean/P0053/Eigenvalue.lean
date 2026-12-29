module

public import P0053.Theorems
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Hermitian

@[expose] public section

namespace P0053

open Finset Real B0167 Matrix WithLp
open B0118 (IsWeight laplacian dotProduct_laplacian_mulVec)

noncomputable section

variable {n : ℕ}

def principalLaplacian (w : Matrix (Fin n) (Fin n) ℝ) (U : Finset (Fin n)) : Matrix U U ℝ :=
  (laplacian w).submatrix Subtype.val Subtype.val

def extendBy (U : Finset (Fin n)) (v : U → ℝ) (x : Fin n) : ℝ :=
  if h : x ∈ U then v ⟨x, h⟩ else 0

theorem extendBy_coe (U : Finset (Fin n)) (v : U → ℝ) (i : U) : extendBy U v i = v i := by
  rw [extendBy, dite_eq_left i.2]

theorem extendBy_of_notMem (U : Finset (Fin n)) (v : U → ℝ) {x : Fin n} (hx : x ∉ U) :
    extendBy U v x = 0 := by
  rw [extendBy, dite_eq_right hx]

theorem sum_eq_sum_subtype (U : Finset (Fin n)) (F : Fin n → ℝ) (hF : ∀ x ∉ U, F x = 0) :
    ∑ x, F x = ∑ i : U, F i := by
  rw [Finset.sum_coe_sort, Finset.sum_subset (Finset.subset_univ U) fun x _ hx => hF x hx]

theorem eq_extendBy {U : Finset (Fin n)} {g : Fin n → ℝ} (hg : ∀ x ∉ U, g x = 0) :
    g = extendBy U (fun i => g i) := by
  funext x
  by_cases hx : x ∈ U
  · rw [extendBy, dite_eq_left hx]
  · rw [extendBy_of_notMem U _ hx, hg x hx]

theorem edgeEnergy_eq_dotProduct {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm)
    (g : Fin n → ℝ) : edgeEnergy w g = g ⬝ᵥ (laplacian w *ᵥ g) :=
  ((dotProduct_laplacian_mulVec w hw g).trans
    (dirichletEnergy_eq_edgeEnergy (fun i j => hw.apply j i) g)).symm

theorem extendBy_quadratic (w : Matrix (Fin n) (Fin n) ℝ) (U : Finset (Fin n)) (v : U → ℝ) :
    extendBy U v ⬝ᵥ (laplacian w *ᵥ extendBy U v) = v ⬝ᵥ (principalLaplacian w U *ᵥ v) := by
  simp only [dotProduct, mulVec]
  rw [sum_eq_sum_subtype U]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_sum_subtype U, extendBy_coe]
    · simp only [extendBy_coe, principalLaplacian, submatrix_apply]
    · intro y hy
      rw [extendBy_of_notMem U v hy, mul_zero]
  · intro x hx
    rw [extendBy_of_notMem U v hx, zero_mul]

theorem extendBy_sq (U : Finset (Fin n)) (v : U → ℝ) :
    ∑ x, extendBy U v x ^ 2 = v ⬝ᵥ v := by
  rw [sum_eq_sum_subtype U]
  · simp only [extendBy_coe, dotProduct, sq]
  · intro x hx
    rw [extendBy_of_notMem U v hx]
    ring

theorem extendBy_ne_zero {U : Finset (Fin n)} {v : U → ℝ} (hv : v ≠ 0) : extendBy U v ≠ 0 := by
  intro h
  refine hv (funext fun i => ?_)
  rw [← extendBy_coe U v i, h]
  rfl

theorem isHermitian_principalLaplacian {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm)
    (U : Finset (Fin n)) : (principalLaplacian w U).IsHermitian := by
  have h : (principalLaplacian w U).IsSymm :=
    ((isSymm_diagonal _).sub hw).submatrix Subtype.val
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact h

theorem le_dirichletEigenvalue_ratio {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {U : Finset (Fin n)} {g : Fin n → ℝ} (hg0 : g ≠ 0) (hgU : ∀ x ∉ U, g x = 0) :
    dirichletEigenvalue w U ≤ edgeEnergy w g / ∑ x, g x ^ 2 := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, ⟨hg0, hgU⟩, rfl⟩
  rintro _ ⟨h, -, rfl⟩
  exact div_nonneg (edgeEnergy_nonneg hw.2.2 h) (Finset.sum_nonneg fun x _ => sq_nonneg _)

theorem rayleigh_eq (w : Matrix (Fin n) (Fin n) ℝ) (U : Finset (Fin n))
    (x : EuclideanSpace ℝ U) :
    RCLike.re (inner ℝ (toEuclideanLin (principalLaplacian w U) x) x) / ‖x‖ ^ 2 =
      ofLp x ⬝ᵥ (principalLaplacian w U *ᵥ ofLp x) / (ofLp x ⬝ᵥ ofLp x) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    RCLike.re_to_real, toLpLin_apply, ofLp_toLp]
  simp only [dotProduct, sq]

theorem cor_least_eigenvalue (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w)
    (U : Finset (Fin n)) (hU : U.Nonempty) :
    (∃ v : U → ℝ, v ≠ 0 ∧ principalLaplacian w U *ᵥ v = dirichletEigenvalue w U • v) ∧
      ∀ (μ : ℝ) (v : U → ℝ), v ≠ 0 → principalLaplacian w U *ᵥ v = μ • v →
        dirichletEigenvalue w U ≤ μ := by
  refine ⟨?_, fun μ v hv hμ => ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hU
    have : Nonempty U := ⟨⟨i₀, hi₀⟩⟩
    have hT := isSymmetric_toEuclideanLin_iff.2 (isHermitian_principalLaplacian hw.1 U)
    have he : Module.End.HasEigenvalue (toEuclideanLin (principalLaplacian w U))
        (dirichletEigenvalue w U) := by
      convert hT.hasEigenvalue_iInf_of_finiteDimensional using 1
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      unfold dirichletEigenvalue
      show sInf _ = sInf (Set.range _)
      congr 1
      ext r
      constructor
      · rintro ⟨g, ⟨hg0, hgU⟩, rfl⟩
        refine ⟨⟨toLp 2 (fun i : U => g i), fun h => hg0 ?_⟩, ?_⟩
        · rw [eq_extendBy hgU]
          have h0 : (fun i : U => g i) = 0 := by
            simpa only [ofLp_toLp, ofLp_zero] using congrArg ofLp h
          rw [h0]
          funext x
          by_cases hx : x ∈ U
          · rw [extendBy, dite_eq_left hx]
            rfl
          · exact extendBy_of_notMem U 0 hx
        · dsimp only
          rw [rayleigh_eq, ofLp_toLp]
          conv_rhs => rw [eq_extendBy hgU]
          rw [edgeEnergy_eq_dotProduct hw.1, extendBy_quadratic, extendBy_sq]
      · rintro ⟨⟨y, hy⟩, rfl⟩
        refine ⟨extendBy U (ofLp y),
          ⟨extendBy_ne_zero fun h => hy ((ofLp_eq_zero 2).1 h),
            fun x hx => extendBy_of_notMem U _ hx⟩, ?_⟩
        dsimp only
        rw [rayleigh_eq, edgeEnergy_eq_dotProduct hw.1, extendBy_quadratic, extendBy_sq]
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    refine ⟨ofLp x, fun h => hx.2 ((ofLp_eq_zero 2).1 h), ?_⟩
    have h2 := congrArg ofLp hx.apply_eq_smul
    rw [ofLp_smul] at h2
    exact h2
  · have h := le_dirichletEigenvalue_ratio hw (extendBy_ne_zero hv)
      fun x hx => extendBy_of_notMem U v hx
    rw [edgeEnergy_eq_dotProduct hw.1, extendBy_quadratic, extendBy_sq, hμ, dotProduct_smul,
      smul_eq_mul, mul_div_assoc, div_self (mt dotProduct_self_eq_zero.1 hv), mul_one] at h
    exact h

theorem cor_profile_attained (w : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (hn : 2 ≤ n) :
    ∃ U : Finset (Fin n), 1 ≤ U.card ∧ 2 * U.card ≤ n ∧
      truncatedProfile w m =
        log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) / dirichletEigenvalue w U := by
  have hS : ((univ : Finset (Finset (Fin n))).filter
      fun U => 1 ≤ U.card ∧ 2 * U.card ≤ n).Nonempty :=
    ⟨{⟨0, by omega⟩}, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.card_singleton _).symm.le, by rw [Finset.card_singleton]; omega⟩⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image _
    (fun U => log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) / dirichletEigenvalue w U) hS
  have hU' := (Finset.mem_filter.1 hU).2
  exact ⟨U, hU'.1, hU'.2, le_antisymm
    (truncatedProfile_le w m hn fun V h1 h2 =>
      hmax V (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))
    (le_truncatedProfile w m hU'.1 hU'.2)⟩

end

end P0053
