module

public import P0048.Gap
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace P0048

open Module Finset LinearMap B0139

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

theorem finrank_sup_map_sub (A : V ≃ₗᵢ[ℂ] V) (W : Submodule ℂ V) :
    (finrank ℂ ↥(W ⊔ W.map A.toLinearEquiv.toLinearMap) : ℝ) - finrank ℂ W =
      subspaceDistance W (W.map A.toLinearEquiv.toLinearMap) / 2 := by
  set M := W.map A.toLinearEquiv.toLinearMap
  have hMW : finrank ℂ M = finrank ℂ W := finrank_map_isometry A W
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W M
  rw [hMW] at h1
  have h2 : (finrank ℂ ↥(W ⊔ M) : ℝ) + finrank ℂ ↥(W ⊓ M) = finrank ℂ W + finrank ℂ W := by
    exact_mod_cast h1
  rw [subspaceDistance, hMW]
  linarith

theorem sum_finrank_sup_map_sub (U : Fin h → V ≃ₗᵢ[ℂ] V) (W : Submodule ℂ V) :
    ∑ j, ((finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) : ℝ) - finrank ℂ W) =
      mapDefect U W / 2 := by
  rw [mapDefect, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => finrank_sup_map_sub (U j) W

theorem cor_irreducible (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hG : HasSpectralGap U κ) (hirr : ∀ Y, IsInvariantUnder U Y → Y = ⊥ ∨ Y = ⊤)
    (hN : 0 < finrank ℂ V) (W : Submodule ℂ V) :
    κ * h / 2 * finrank ℂ W * (1 - (finrank ℂ W : ℝ) / finrank ℂ V) ≤
      ∑ j, ((finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) : ℝ) - finrank ℂ W) := by
  have hss : ∀ Y, IsInvariantUnder U Y →
      finrank ℂ V * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ W * finrank ℂ Y := by
    intro Y hY
    rcases hirr Y hY with rfl | rfl
    · simp
    · rw [inf_top_eq, finrank_top, mul_comm]
  have hM3 := semistable_mapDefect U hh hκ hG W hss
  have hN' : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hN
  have h3 : κ * h * finrank ℂ W * ((finrank ℂ V : ℝ) - finrank ℂ W) / finrank ℂ V ≤
      mapDefect U W := by
    rw [div_le_iff₀ hN']
    linarith
  have e : κ * h / 2 * finrank ℂ W * (1 - (finrank ℂ W : ℝ) / finrank ℂ V) =
      κ * h * finrank ℂ W * ((finrank ℂ V : ℝ) - finrank ℂ W) / finrank ℂ V / 2 := by
    field_simp
  rw [sum_finrank_sup_map_sub, e]
  linarith

theorem cor_irreducible_half (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hG : HasSpectralGap U κ) (hirr : ∀ Y, IsInvariantUnder U Y → Y = ⊥ ∨ Y = ⊤)
    (hN : 0 < finrank ℂ V) (W : Submodule ℂ V) (hW : 2 * finrank ℂ W ≤ finrank ℂ V) :
    κ * h * finrank ℂ W / 4 ≤
      ∑ j, ((finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) : ℝ) - finrank ℂ W) := by
  refine le_trans ?_ (cor_irreducible U hh hκ hG hirr hN W)
  have hN' : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hN
  have hw : (2 : ℝ) * finrank ℂ W ≤ finrank ℂ V := by exact_mod_cast hW
  have h1 : (finrank ℂ W : ℝ) / finrank ℂ V ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']
    linarith
  have h2 : 0 ≤ κ * h / 2 * finrank ℂ W := by positivity
  have h3 := mul_le_mul_of_nonneg_left
    (show (1 : ℝ) / 2 ≤ 1 - (finrank ℂ W : ℝ) / finrank ℂ V by linarith) h2
  linarith

theorem cor_half_density (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hG : HasSpectralGap U κ) (W : Submodule ℂ V)
    (hW : ∀ Y, IsInvariantUnder U Y → 2 * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ Y) :
    κ * h * finrank ℂ W ≤ 2 * mapDefect U W :=
  (invariant_subspace_approximation U hh hκ hG _ ⊤ (isInvariantUnder_top U) rfl W le_top).1
    fun Y hY _ => hW Y hY

theorem cor_irreducible_half_of_displacement (U : Fin h → V ≃ₗᵢ[ℂ] V) (hh : 0 < h) {α : ℝ}
    (hα0 : 0 < α)
    (hα : ∀ T : V →ₗ[ℂ] V, (∀ X, IsCommuting U X → hilbertSchmidtInner X T = 0) → T ≠ 0 →
      ∃ j, α ^ 2 * hilbertSchmidtNormSq T ≤
        hilbertSchmidtNormSq ((U j).toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ
          (U j).symm.toLinearEquiv.toLinearMap - T))
    (hirr : ∀ Y, IsInvariantUnder U Y → Y = ⊥ ∨ Y = ⊤)
    (hN : 0 < finrank ℂ V) (W : Submodule ℂ V) (hW : 2 * finrank ℂ W ≤ finrank ℂ V) :
    α ^ 2 * finrank ℂ W / 4 ≤
      ∑ j, ((finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) : ℝ) - finrank ℂ W) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have := cor_irreducible_half U hh (div_pos (pow_pos hα0 2) hh')
    (cor_gap_of_displacement U hh hα) hirr hN W hW
  rwa [div_mul_cancel₀ _ hh'.ne'] at this

theorem deviation_eq_zero_of_irreducible (U : Fin h → V ≃ₗᵢ[ℂ] V)
    (hirr : ∀ Y, IsInvariantUnder U Y → Y = ⊥ ∨ Y = ⊤) (hN : 0 < finrank ℂ V)
    {S : V →ₗ[ℂ] V} (hS : IsCommuting U S) (htr : hilbertSchmidtInner LinearMap.id S = 0) :
    S = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hN
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue S
  have hY : IsInvariantUnder U (Module.End.eigenspace S μ) := by
    intro j v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← hS j v, hv, map_smul]
  have htop : Module.End.eigenspace S μ = ⊤ := by
    rcases hirr _ hY with h0 | h0
    · exact absurd h0 (Module.End.hasEigenvalue_iff.1 hμ)
    · exact h0
  have hSμ : S = μ • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ Module.End.eigenspace S μ := by
      rw [htop]
      exact Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, LinearMap.smul_apply, LinearMap.id_apply]
  have hμ0 : μ = 0 := by
    rw [hSμ, hilbertSchmidtInner_smul_right, hilbertSchmidtInner_self,
      hilbertSchmidtNormSq_id] at htr
    have hNc : ((finrank ℂ V : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    exact (mul_eq_zero.1 htr).resolve_right hNc
  rw [hSμ, hμ0, zero_smul]

theorem cor_irreducible_max_of_displacement (U : Fin h → V ≃ₗᵢ[ℂ] V) (hh : 0 < h) {α : ℝ}
    (hα : ∀ T : V →ₗ[ℂ] V, (∀ X, IsCommuting U X → hilbertSchmidtInner X T = 0) → T ≠ 0 →
      ∃ j, α ^ 2 * hilbertSchmidtNormSq T ≤
        hilbertSchmidtNormSq ((U j).toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ
          (U j).symm.toLinearEquiv.toLinearMap - T))
    (hirr : ∀ Y, IsInvariantUnder U Y → Y = ⊥ ∨ Y = ⊤) (hN : 0 < finrank ℂ V)
    (W : Submodule ℂ V) :
    ∃ j, α ^ 2 / 2 * finrank ℂ W * (1 - (finrank ℂ W : ℝ) / finrank ℂ V) ≤
      (finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) : ℝ) - finrank ℂ W := by
  obtain ⟨Z, hZ⟩ := exists_isCommutantProjection U (projectionOnto W)
  obtain ⟨hq, -, htr, -, -, hSc⟩ := hZ.facts hN
  have hS0 := deviation_eq_zero_of_irreducible U hirr hN hSc htr
  rw [hS0, hilbertSchmidtNormSq_zero, sub_zero] at hq
  have hN' : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hN
  have hval : (finrank ℂ W : ℝ) * (1 - (finrank ℂ W : ℝ) / finrank ℂ V) =
      hilbertSchmidtNormSq (projectionOnto W - Z) := by
    rw [hq]
    field_simp
  have hpos : ∀ j, (0 : ℝ) ≤
      (finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) : ℝ) - finrank ℂ W := by
    intro j
    have h1 : finrank ℂ W ≤ finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) :=
      Submodule.finrank_mono le_sup_left
    have h2 : (finrank ℂ W : ℝ) ≤
        finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) := by exact_mod_cast h1
    linarith
  by_cases hT0 : projectionOnto W - Z = 0
  · refine ⟨⟨0, hh⟩, ?_⟩
    rw [mul_assoc, hval, hT0, hilbertSchmidtNormSq_zero, mul_zero]
    exact hpos _
  · obtain ⟨j, hj⟩ := hα _ hZ.orthogonal hT0
    refine ⟨j, ?_⟩
    rw [conj_sub_eq_commutator_comp, hilbertSchmidtNormSq_comp_isometryEquiv,
      commutator_sub_of_isCommuting hZ.commuting] at hj
    have h2 := hilbertSchmidtNormSq_commutator_projectionOnto (U j) W
    rw [mul_assoc, hval, finrank_sup_map_sub]
    linarith

theorem cor_irreducible_max_half_of_displacement (U : Fin h → V ≃ₗᵢ[ℂ] V) (hh : 0 < h)
    {α : ℝ}
    (hα : ∀ T : V →ₗ[ℂ] V, (∀ X, IsCommuting U X → hilbertSchmidtInner X T = 0) → T ≠ 0 →
      ∃ j, α ^ 2 * hilbertSchmidtNormSq T ≤
        hilbertSchmidtNormSq ((U j).toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ
          (U j).symm.toLinearEquiv.toLinearMap - T))
    (hirr : ∀ Y, IsInvariantUnder U Y → Y = ⊥ ∨ Y = ⊤) (hN : 0 < finrank ℂ V)
    (W : Submodule ℂ V) (hW : 2 * finrank ℂ W ≤ finrank ℂ V) :
    ∃ j, α ^ 2 * finrank ℂ W / 4 ≤
      (finrank ℂ ↥(W ⊔ W.map (U j).toLinearEquiv.toLinearMap) : ℝ) - finrank ℂ W := by
  obtain ⟨j, hj⟩ := cor_irreducible_max_of_displacement U hh hα hirr hN W
  refine ⟨j, le_trans ?_ hj⟩
  have hN' : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hN
  have hw : (2 : ℝ) * finrank ℂ W ≤ finrank ℂ V := by exact_mod_cast hW
  have h1 : (finrank ℂ W : ℝ) / finrank ℂ V ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']
    linarith
  have h2 : 0 ≤ α ^ 2 / 2 * finrank ℂ W := by positivity
  have h3 := mul_le_mul_of_nonneg_left
    (show (1 : ℝ) / 2 ≤ 1 - (finrank ℂ W : ℝ) / finrank ℂ V by linarith) h2
  linarith

end P0048
