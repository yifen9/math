module

public import P0065.Theorems
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing

public section

noncomputable section

namespace P0065

open B0176 Matrix Module

universe u

theorem mem_span_of_cross_eq_zero {F : Type*} [Field F] {v w : Fin 3 → F} (hv : v ≠ 0)
    (h : v ⨯₃ w = 0) : w ∈ Submodule.span F {v} := by
  rw [Submodule.mem_span_singleton]
  by_contra hw
  push Not at hw
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hv).mpr hw)) h

theorem three_le_of_cross_decomposition {F : Type*} [Field F] {s : ℕ}
    (A₀ : Matrix (Fin 3) (Fin s) F) (B₀ : Matrix (Fin s) (Fin 3) F)
    (A₁ : Fin 3 → Matrix (Fin 3) (Fin s) F) (B₁ : Fin 3 → Matrix (Fin s) (Fin 3) F)
    (h₀ : A₀ * B₀ = 0)
    (h₁ : ∀ i (w v : Fin 3 → F), w ⬝ᵥ ((A₀ * B₁ i + A₁ i * B₀) *ᵥ v) = (v ⨯₃ w) i) :
    3 ≤ s := by
  have key : ∀ w ∈ LinearMap.ker A₀ᵀ.mulVecLin, ∀ v ∈ LinearMap.ker B₀.mulVecLin,
      v ⨯₃ w = 0 := by
    intro w hw v hv
    have hw' : A₀ᵀ *ᵥ w = 0 := hw
    have hv' : B₀ *ᵥ v = 0 := hv
    rw [Matrix.mulVec_transpose] at hw'
    funext i
    rw [← h₁ i w v, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv',
      Matrix.mulVec_zero, add_zero, Matrix.dotProduct_mulVec, hw']
    simp
  have hR : LinearMap.range B₀.mulVecLin ≤ LinearMap.ker A₀.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      h₀, Matrix.zero_mulVec]
  have hsum : finrank F (LinearMap.ker A₀ᵀ.mulVecLin) +
      finrank F (LinearMap.ker B₀.mulVecLin) ≤ 3 := by
    have hW3 := Submodule.finrank_le (LinearMap.ker A₀ᵀ.mulVecLin)
    have hV3 := Submodule.finrank_le (LinearMap.ker B₀.mulVecLin)
    rw [Module.finrank_fin_fun] at hW3 hV3
    by_cases hV : LinearMap.ker B₀.mulVecLin = ⊥
    · rw [hV, finrank_bot]
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hW1 : finrank F (LinearMap.ker A₀ᵀ.mulVecLin) ≤ 1 :=
      (Submodule.finrank_mono fun w hw => mem_span_of_cross_eq_zero hv0 (key w hw v hv)).trans
        (finrank_span_singleton hv0).le
    by_cases hW : LinearMap.ker A₀ᵀ.mulVecLin = ⊥
    · rw [hW, finrank_bot]
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hV1 : finrank F (LinearMap.ker B₀.mulVecLin) ≤ 1 :=
      (Submodule.finrank_mono fun v' hv' => mem_span_of_cross_eq_zero hw0
        (by rw [← cross_anticomm, key w hw v' hv', neg_zero])).trans
        (finrank_span_singleton hw0).le
    omega
  have hA := A₀.mulVecLin.finrank_range_add_finrank_ker
  have hAt := A₀ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have hB := B₀.mulVecLin.finrank_range_add_finrank_ker
  have ht : finrank F (LinearMap.range A₀ᵀ.mulVecLin) =
      finrank F (LinearMap.range A₀.mulVecLin) := Matrix.rank_transpose A₀
  have hRk := Submodule.finrank_mono hR
  rw [Module.finrank_fin_fun] at hA hAt hB
  omega

variable (k : Type u) [Field k]

def koszulMatrix : Mat (MvPowerSeries (Fin 3) k) 3 3 :=
  !![0, -MvPowerSeries.X 2, MvPowerSeries.X 1;
    MvPowerSeries.X 2, 0, -MvPowerSeries.X 0;
    -MvPowerSeries.X 1, MvPowerSeries.X 0, 0]

variable {k}

theorem coeff_single_mul (i : Fin 3) (f g : MvPowerSeries (Fin 3) k) :
    MvPowerSeries.coeff (Finsupp.single i 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single i 1) g +
        MvPowerSeries.coeff (Finsupp.single i 1) f * MvPowerSeries.constantCoeff g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    Finset.Nat.sum_antidiagonal_succ]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem koszulMatrix_constantCoeff :
    (koszulMatrix k).map MvPowerSeries.constantCoeff = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [koszulMatrix]

theorem koszulMatrix_coeff (i : Fin 3) (w v : Fin 3 → k) :
    w ⬝ᵥ ((koszulMatrix k).map (MvPowerSeries.coeff (Finsupp.single i 1)) *ᵥ v) =
      (v ⨯₃ w) i := by
  fin_cases i <;>
    simp [koszulMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply,
      MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff] <;> ring

theorem map_coeff_mul (i : Fin 3) {s : ℕ} (P : Mat (MvPowerSeries (Fin 3) k) 3 s)
    (Q : Mat (MvPowerSeries (Fin 3) k) s 3) :
    (P * Q).map (MvPowerSeries.coeff (Finsupp.single i 1)) =
      P.map MvPowerSeries.constantCoeff * Q.map (MvPowerSeries.coeff (Finsupp.single i 1)) +
        P.map (MvPowerSeries.coeff (Finsupp.single i 1)) * Q.map MvPowerSeries.constantCoeff := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, coeff_single_mul,
    Finset.sum_add_distrib]

theorem innerRank_koszulMatrix : innerRank (koszulMatrix k) = 3 := by
  refine le_antisymm (innerRank_le_width _) (le_innerRank fun s P Q h => ?_)
  refine three_le_of_cross_decomposition (P.map MvPowerSeries.constantCoeff)
    (Q.map MvPowerSeries.constantCoeff)
    (fun i => P.map (MvPowerSeries.coeff (Finsupp.single i 1)))
    (fun i => Q.map (MvPowerSeries.coeff (Finsupp.single i 1))) ?_ fun i w v => ?_
  · rw [← Matrix.map_mul, ← h, koszulMatrix_constantCoeff]
  · rw [← map_coeff_mul, ← h, koszulMatrix_coeff]

theorem rank_koszulMatrix (L : Type*) [Field L] [Algebra (MvPowerSeries (Fin 3) k) L]
    [IsFractionRing (MvPowerSeries (Fin 3) k) L] :
    ((koszulMatrix k).map (algebraMap (MvPowerSeries (Fin 3) k) L)).rank = 2 := by
  set φ := algebraMap (MvPowerSeries (Fin 3) k) L
  let w : Fin 3 → L := ![φ (MvPowerSeries.X 0), φ (MvPowerSeries.X 1), φ (MvPowerSeries.X 2)]
  have hmul : ∀ v, (koszulMatrix k).map φ *ᵥ v = w ⨯₃ v := by
    intro v
    funext i
    fin_cases i <;>
      simp [koszulMatrix, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring
  have hX : (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) k) ≠ 0 := fun h => by
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) 1)) h
    simp [MvPowerSeries.coeff_X] at this
  have hw : w ≠ 0 := fun h => by
    have h0 := congrFun h 0
    have h1 : φ (MvPowerSeries.X 0) = φ 0 := by simpa [w] using h0
    exact hX (IsFractionRing.injective (MvPowerSeries (Fin 3) k) L h1)
  have hker : LinearMap.ker ((koszulMatrix k).map φ).mulVecLin = Submodule.span L {w} := by
    refine le_antisymm (fun v hv => mem_span_of_cross_eq_zero hw ?_) ?_
    · rw [← hmul]
      exact hv
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        Matrix.mulVecLin_apply, hmul, cross_self]
  have h := ((koszulMatrix k).map φ).mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_span_singleton hw, Module.finrank_fin_fun] at h
  unfold Matrix.rank
  omega

theorem koszul_ranks (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [Algebra (MvPowerSeries (Fin 3) (ZMod p)) L]
    [IsFractionRing (MvPowerSeries (Fin 3) (ZMod p)) L] :
    ((koszulMatrix (ZMod p)).map (algebraMap (MvPowerSeries (Fin 3) (ZMod p)) L)).rank = 2 ∧
      innerRank (koszulMatrix (ZMod p)) = 3 :=
  ⟨rank_koszulMatrix L, innerRank_koszulMatrix⟩

end P0065
