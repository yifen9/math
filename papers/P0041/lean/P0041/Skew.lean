module

public import B0120
public import Mathlib.LinearAlgebra.Matrix.Notation

public section

namespace P0041

open Module Matrix B0120

variable (K : Type*) [Field K]

def skew3 : Fin 3 → Matrix (Fin 3) (Fin 3) K :=
  ![!![0, 1, 0; -1, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0], !![0, 0, 0; 0, 0, 1; 0, -1, 0]]

variable {K}

theorem skew3_mulVec (v : Fin 3 → K) :
    skew3 K 0 *ᵥ v = ![v 1, -v 0, 0] ∧ skew3 K 1 *ᵥ v = ![v 2, 0, -v 0] ∧
      skew3 K 2 *ᵥ v = ![0, v 2, -v 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [skew3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem two_le_finrank_of_pair {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) {x y : V} (hx : x ∈ W) (hy : y ∈ W)
    (h : ∀ s t : K, s • x + t • y = 0 → s = 0 ∧ t = 0) : 2 ≤ finrank K W := by
  have hli : LinearIndependent K ![x, y] := LinearIndependent.pair_iff.2 h
  have h1 := finrank_span_eq_card hli
  have hle : Submodule.span K (Set.range ![x, y]) ≤ W :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by fin_cases i <;> simp [hx, hy])
  have h2 := Submodule.finrank_mono hle
  rw [h1, Fintype.card_fin] at h2
  exact h2

theorem two_le_finrank_skew3 (U : Submodule K (Fin 3 → K)) {v : Fin 3 → K} (hv : v ∈ U)
    (hv0 : v ≠ 0) : 2 ≤ finrank K ↥(⨆ i, U.map (skew3 K i).mulVecLin) := by
  have hW : ∀ i, skew3 K i *ᵥ v ∈ ⨆ j, U.map (skew3 K j).mulVecLin := fun i =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem (f := (skew3 K i).mulVecLin) hv)
  obtain ⟨h0, h1, h2⟩ := skew3_mulVec v
  by_cases a0 : v 0 = 0
  · by_cases a1 : v 1 = 0
    · have a2 : v 2 ≠ 0 := fun a2 => hv0 (funext fun i => by fin_cases i <;> simp [a0, a1, a2])
      refine two_le_finrank_of_pair _ (hW 1) (hW 2) fun s t hst => ?_
      rw [h1, h2] at hst
      have e0 := congrFun hst 0
      have e1 := congrFun hst 1
      simp [a2] at e0 e1
      exact ⟨e0, e1⟩
    · refine two_le_finrank_of_pair _ (hW 0) (hW 2) fun s t hst => ?_
      rw [h0, h2] at hst
      have e0 := congrFun hst 0
      have e2 := congrFun hst 2
      simp [a1] at e0 e2
      exact ⟨e0, e2⟩
  · refine two_le_finrank_of_pair _ (hW 0) (hW 1) fun s t hst => ?_
    rw [h0, h1] at hst
    have e1 := congrFun hst 1
    have e2 := congrFun hst 2
    simp [a0] at e1 e2
    exact ⟨e1, e2⟩

theorem skew3_ncRank : ncRank (fun i => (skew3 K i).mulVecLin) = 3 := by
  refine le_antisymm ?_ (le_ncRank _ fun U => ?_)
  · refine (ncRank_le_finrank_iSup _).trans ?_
    have := Submodule.finrank_le (⨆ i, LinearMap.range (skew3 K i).mulVecLin)
    rwa [Module.finrank_fin_fun] at this
  · show 3 ≤ finrank K (Fin 3 → K) - finrank K U +
      finrank K ↥(⨆ i, U.map (skew3 K i).mulVecLin)
    have hU3 := Submodule.finrank_le U
    rw [Module.finrank_fin_fun] at hU3 ⊢
    by_cases hU0 : U = ⊥
    · rw [hU0, finrank_bot]
      omega
    by_cases hUT : U = ⊤
    · have hT : (⨆ i, U.map (skew3 K i).mulVecLin) = ⊤ := by
        refine eq_top_iff.2 fun x _ => ?_
        have hm : ∀ i (u : Fin 3 → K), skew3 K i *ᵥ u ∈ ⨆ j, U.map (skew3 K j).mulVecLin :=
          fun i u => Submodule.mem_iSup_of_mem i
            (Submodule.mem_map_of_mem (f := (skew3 K i).mulVecLin) (r := u)
              (by rw [hUT]; exact Submodule.mem_top))
        have e : x = skew3 K 0 *ᵥ ![-x 1, x 0, 0] + skew3 K 1 *ᵥ ![-x 2, 0, 0] := by
          rw [(skew3_mulVec _).1, (skew3_mulVec _).2.1]
          ext i
          fin_cases i <;> simp
        rw [e]
        exact Submodule.add_mem _ (hm 0 _) (hm 1 _)
      rw [hT, finrank_top, Module.finrank_fin_fun]
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    have h2 := two_le_finrank_skew3 U hv hv0
    have hU2 : finrank K U ≠ 3 := fun h => hUT (Submodule.eq_top_of_finrank_eq (by
      rw [h, Module.finrank_fin_fun]))
    omega

theorem skew3_rank_le (a : Fin 3 → K) : (∑ i, a i • skew3 K i).rank ≤ 2 := by
  by_cases ha : a = 0
  · subst ha
    simp
  have hw0 : ![a 2, -a 1, a 0] ≠ 0 := fun h => ha (funext fun i => by
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp at e0 e1 e2
    fin_cases i <;> simp [e0, e1, e2])
  have hw : ![a 2, -a 1, a 0] ∈ LinearMap.ker (∑ i, a i • skew3 K i).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sum_mulVec, Fin.sum_univ_three,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, (skew3_mulVec _).1,
      (skew3_mulVec _).2.1, (skew3_mulVec _).2.2]
    ext i
    fin_cases i <;> simp <;> ring
  have h1 : 1 ≤ finrank K ↥(LinearMap.ker (∑ i, a i • skew3 K i).mulVecLin) := by
    have := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).2 hw)
    rwa [finrank_span_singleton hw0] at this
  have h2 := LinearMap.finrank_range_add_finrank_ker (∑ i, a i • skew3 K i).mulVecLin
  rw [Module.finrank_fin_fun] at h2
  have h3 : (∑ i, a i • skew3 K i).rank +
      finrank K ↥(LinearMap.ker (∑ i, a i • skew3 K i).mulVecLin) = 3 := h2
  omega

theorem skew3_ncRank_gt_rank :
    ncRank (fun i => (skew3 K i).mulVecLin) = 3 ∧ ∀ a : Fin 3 → K,
      (∑ i, a i • skew3 K i).rank ≤ 2 :=
  ⟨skew3_ncRank, skew3_rank_le⟩

end P0041
