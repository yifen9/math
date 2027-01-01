module

public import P0063.Theorems
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.Module.FinitePresentation

@[expose] public section

noncomputable section

namespace P0063

open B0176
open scoped Matrix

universe u

section Flat

variable {S : Type u} [CommRing S]

theorem apply_eq_sum_single {m : ℕ} {N : Type*} [AddCommGroup N] [Module S N]
    (g : (Fin m → S) →ₗ[S] N) (w : Fin m → S) : g w = ∑ j, w j • g (Pi.single j 1) := by
  have hw : w = ∑ j, w j • (Pi.single j 1 : Fin m → S) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp only [map_smul]

theorem flat_iff_matrix {p : ℕ} (M : Submodule S (Fin p → S)) :
    Module.Flat S M ↔ ∀ (m n : ℕ) (Z : Mat S p m) (R : Mat S m n),
      (∀ j, (fun i => Z i j) ∈ M) → Z * R = 0 →
      ∃ (k : ℕ) (W : Mat S p k) (D : Mat S k m),
        (∀ l, (fun i => W i l) ∈ M) ∧ Z = W * D ∧ D * R = 0 := by
  constructor
  · intro hflat m n Z R hZ hZR
    let z : Fin m → M := fun j => ⟨fun i => Z i j, hZ j⟩
    let x : (Fin m → S) →ₗ[S] M := Fintype.linearCombination S z
    have hcoe : ∀ w : Fin m → S, ((x w : M) : Fin p → S) = Z *ᵥ w := by
      intro w
      funext i
      simp [x, z, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, mul_comm]
    have hxf : x ∘ₗ Matrix.mulVecLin R = 0 := by
      refine LinearMap.ext fun c => Subtype.ext ?_
      rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, hcoe, Matrix.mulVec_mulVec, hZR,
        Matrix.zero_mulVec]
      rfl
    obtain ⟨k, a, y, hxy, haf⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hxf
    let W : Mat S p k := Matrix.of fun i l => ((y (Finsupp.single l 1) : M) : Fin p → S) i
    let D : Mat S k m := Matrix.of fun l j => a (Pi.single j 1) l
    have hy : ∀ g : Fin k →₀ S, ((y g : M) : Fin p → S) = W *ᵥ (g : Fin k → S) := by
      intro g
      have hs : ∀ l, y (Finsupp.single l (g l)) = g l • y (Finsupp.single l 1) := fun l => by
        rw [← map_smul, Finsupp.smul_single_one]
      conv_lhs => rw [← Finsupp.univ_sum_single g, map_sum]
      funext i
      simp [hs, W, Matrix.mulVec, dotProduct, mul_comm]
    refine ⟨k, W, D, fun l => (y (Finsupp.single l 1)).2, ?_, ?_⟩
    · refine Matrix.ext fun i j => ?_
      have h1 : Z *ᵥ Pi.single j 1 = W *ᵥ (a (Pi.single j 1) : Fin k → S) := by
        rw [← hcoe, hxy, LinearMap.comp_apply, hy]
      have h2 := congrFun h1 i
      rw [Matrix.mulVec_single_one] at h2
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, D] using h2
    · refine Matrix.ext fun l c => ?_
      have h1 : a (R *ᵥ Pi.single c 1) = 0 := by
        have h0 := LinearMap.congr_fun haf (Pi.single c 1)
        simpa using h0
      have h2 : (a (R *ᵥ Pi.single c 1)) l = (D * R) l c := by
        rw [apply_eq_sum_single a]
        simp [D, Matrix.mul_apply, mul_comm]
      rw [← h2, h1]
      simp
  · intro h
    refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
    let Z : Mat S p l := Matrix.of fun i j => (x j : Fin p → S) i
    let R : Mat S l 1 := Matrix.of fun j _ => f j
    have hZR : Z * R = 0 := by
      refine Matrix.ext fun i c => ?_
      have h1 := congrArg (fun y : M => (y : Fin p → S) i) hfx
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at h1
      simpa [Z, R, Matrix.mul_apply, mul_comm] using h1
    obtain ⟨k, W, D, hW, hZW, hDR⟩ := h l 1 Z R (fun j => (x j).2) hZR
    refine ⟨k, fun i j => D j i, fun j => ⟨fun i => W i j, hW j⟩, fun i => ?_, fun j => ?_⟩
    · apply Subtype.ext
      funext i'
      have h1 := congrFun (congrFun hZW i') i
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      simpa [Z, Matrix.mul_apply, mul_comm] using h1
    · have h1 := congrFun (congrFun hDR j) 0
      simpa [R, Matrix.mul_apply, mul_comm] using h1

theorem flatKernel_iff_flat {a b : ℕ} (A : Mat S a b) :
    FlatKernel A ↔ Module.Flat S (LinearMap.ker (Matrix.mulVecLin A)) := by
  rw [flat_iff_matrix]
  have hmem : ∀ {m : ℕ} (Z : Mat S b m),
      (∀ j, (fun i => Z i j) ∈ LinearMap.ker (Matrix.mulVecLin A)) ↔ A * Z = 0 := by
    intro m Z
    constructor
    · intro h
      refine Matrix.ext fun i j => ?_
      have h1 := h j
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1
      have h2 := congrFun h1 i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h2
    · intro h j
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext i
      have h1 := congrFun (congrFun h i) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
  constructor
  · intro hA m n Z R hZ hZR
    obtain ⟨l, U, D, h1, h2, h3⟩ := hA m n Z R ((hmem Z).1 hZ) hZR
    exact ⟨l, U, D, (hmem U).2 h1, h2, h3⟩
  · intro h m n Z R hAZ hZR
    obtain ⟨k, W, D, h1, h2, h3⟩ := h m n Z R ((hmem Z).2 hAZ) hZR
    exact ⟨k, W, D, (hmem W).1 h1, h2, h3⟩

theorem flatColumnSpace_iff_flat {a b : ℕ} (A : Mat S a b) :
    FlatColumnSpace A ↔ Module.Flat S (LinearMap.range (Matrix.mulVecLin A)) := by
  rw [flat_iff_matrix]
  have hcol : ∀ {m : ℕ} (Z : Mat S b m) (j : Fin m),
      (fun i => (A * Z) i j) ∈ LinearMap.range (Matrix.mulVecLin A) := by
    intro m Z j
    refine ⟨fun i => Z i j, ?_⟩
    funext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hlift : ∀ {m : ℕ} (W : Mat S a m),
      (∀ j, (fun i => W i j) ∈ LinearMap.range (Matrix.mulVecLin A)) →
      ∃ U : Mat S b m, A * U = W := by
    intro m W hW
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply] at hW
    choose U hU using hW
    refine ⟨Matrix.of fun i j => U j i, Matrix.ext fun i j => ?_⟩
    have h1 := congrFun (hU j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
  constructor
  · intro hA m n Z' R hZ' hZR
    obtain ⟨Z, hAZ⟩ := hlift Z' hZ'
    obtain ⟨l, U, D, h1, h2⟩ := hA m n Z R (by rw [hAZ, hZR])
    refine ⟨l, A * U, D, hcol U, ?_, h2⟩
    rw [← hAZ]
    exact h1
  · intro h m n Z R hAZR
    obtain ⟨k, W, D, hW, h1, h2⟩ := h m n (A * Z) R (hcol Z) hAZR
    obtain ⟨U, hAU⟩ := hlift W hW
    refine ⟨k, U, D, ?_, h2⟩
    rw [hAU]
    exact h1

end Flat

section Coherent

variable {S : Type u} [Ring S]

theorem mem_ker_linearCombination_iff {a b : ℕ} (v : Fin a → Fin b → S) (c : Fin a → Sᵐᵒᵖ) :
    c ∈ LinearMap.ker (Fintype.linearCombination Sᵐᵒᵖ v) ↔
      ∀ i, ∑ j, v j i * MulOpposite.unop (c j) = 0 := by
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, Pi.zero_apply]

theorem ker_fg_iff {a b : ℕ} (v : Fin a → Fin b → S) :
    (LinearMap.ker (Fintype.linearCombination Sᵐᵒᵖ v)).FG ↔
      ∃ (l : ℕ) (U : Mat S a l), SpansKernel (Matrix.of fun i j => v j i : Mat S b a) U := by
  constructor
  · intro h
    obtain ⟨l, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
    have hgk : ∀ m, g m ∈ LinearMap.ker (Fintype.linearCombination Sᵐᵒᵖ v) := fun m => by
      rw [← hg]
      exact Submodule.subset_span ⟨m, rfl⟩
    refine ⟨l, Matrix.of fun j m => MulOpposite.unop (g m j), ?_, fun y hy => ?_⟩
    · refine Matrix.ext fun i m => ?_
      have h1 := (mem_ker_linearCombination_iff v (g m)).mp (hgk m) i
      simpa [Matrix.mul_apply] using h1
    · have hc : (fun j => MulOpposite.op (y j 0)) ∈
          LinearMap.ker (Fintype.linearCombination Sᵐᵒᵖ v) := by
        rw [mem_ker_linearCombination_iff]
        intro i
        have h1 := congrFun (congrFun hy i) 0
        simpa [Matrix.mul_apply] using h1
      rw [← hg, Submodule.mem_span_range_iff_exists_fun] at hc
      obtain ⟨e, he⟩ := hc
      refine ⟨Matrix.of fun m _ => MulOpposite.unop (e m), Matrix.ext fun j k => ?_⟩
      rw [Subsingleton.elim k 0]
      have h1 := congrArg MulOpposite.unop (congrFun he j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.unop_sum,
        MulOpposite.unop_mul, MulOpposite.unop_op] at h1
      simp only [Matrix.mul_apply, Matrix.of_apply]
      exact h1.symm
  · rintro ⟨l, U, hAU, hspan⟩
    refine Submodule.fg_iff_exists_fin_generating_family.mpr
      ⟨l, fun m j => MulOpposite.op (U j m), le_antisymm ?_ fun c hc => ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      rw [SetLike.mem_coe, mem_ker_linearCombination_iff]
      intro i
      have h1 := congrFun (congrFun hAU i) m
      simpa [Matrix.mul_apply] using h1
    · rw [mem_ker_linearCombination_iff] at hc
      obtain ⟨d, hd⟩ := hspan (Matrix.of fun j _ => MulOpposite.unop (c j)) (by
        refine Matrix.ext fun i k => ?_
        simpa [Matrix.mul_apply] using hc i)
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun m => MulOpposite.op (d m 0), funext fun j => ?_⟩
      apply MulOpposite.unop_injective
      have h1 := congrFun (congrFun hd j) 0
      simp only [Matrix.of_apply, Matrix.mul_apply] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.unop_sum,
        MulOpposite.unop_mul, MulOpposite.unop_op]
      exact h1.symm

theorem finitePresentation_range_iff {a b : ℕ} (v : Fin a → Fin b → S) :
    Module.FinitePresentation Sᵐᵒᵖ (LinearMap.range (Fintype.linearCombination Sᵐᵒᵖ v)) ↔
      (LinearMap.ker (Fintype.linearCombination Sᵐᵒᵖ v)).FG := by
  rw [← LinearMap.ker_rangeRestrict]
  exact (Module.FinitePresentation.fg_ker_iff _ (LinearMap.surjective_rangeRestrict _)).symm

theorem isRightCoherent_iff_finitePresentation :
    IsRightCoherent S ↔ ∀ (b : ℕ) (N : Submodule Sᵐᵒᵖ (Fin b → S)), N.FG →
      Module.FinitePresentation Sᵐᵒᵖ N := by
  constructor
  · intro h b N hN
    obtain ⟨a, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hN
    have hr : LinearMap.range (Fintype.linearCombination Sᵐᵒᵖ v) = N := by
      rw [Fintype.range_linearCombination, hv]
    have hfp : Module.FinitePresentation Sᵐᵒᵖ
        (LinearMap.range (Fintype.linearCombination Sᵐᵒᵖ v)) :=
      (finitePresentation_range_iff v).mpr ((ker_fg_iff v).mpr (h _))
    exact Module.FinitePresentation.of_equiv (LinearEquiv.ofEq _ _ hr)
  · intro h a b A
    let v : Fin b → Fin a → S := fun j i => A i j
    have hN : (LinearMap.range (Fintype.linearCombination Sᵐᵒᵖ v)).FG := by
      rw [Fintype.range_linearCombination]
      exact Submodule.fg_span (Set.finite_range v)
    obtain ⟨l, U, hU⟩ := (ker_fg_iff v).mp ((finitePresentation_range_iff v).mp (h a _ hN))
    exact ⟨l, U, hU⟩

end Coherent

end P0063
