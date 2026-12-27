module

public import P0048.Kazhdan

@[expose] public section

namespace P0048

open Module Finset LinearMap B0139

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

def commutatorMap (A : V ≃ₗᵢ[ℂ] V) : (V →ₗ[ℂ] V) →ₗ[ℂ] (V →ₗ[ℂ] V) where
  toFun T := commutator A T
  map_add' S T := by
    refine LinearMap.ext fun v => ?_
    simp only [B0139.commutator, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, map_add]
    abel
  map_smul' c T := by
    refine LinearMap.ext fun v => ?_
    simp only [B0139.commutator, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_smul, RingHom.id_apply, smul_sub]

omit [FiniteDimensional ℂ V] in
theorem commutatorMap_apply (A : V ≃ₗᵢ[ℂ] V) (T : V →ₗ[ℂ] V) :
    commutatorMap A T = commutator A T := rfl

theorem exists_hasSpectralGap (U : Fin h → V ≃ₗᵢ[ℂ] V) (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ HasSpectralGap U κ := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  set C : Submodule ℂ (PiLp 2 (fun _ : Fin (finrank ℂ V) => V)) :=
    (commutant U).map (hsEquiv (V := V)).toLinearMap
  let L : Cᗮ →ₗ[ℂ] (Fin h → PiLp 2 (fun _ : Fin (finrank ℂ V) => V)) :=
    LinearMap.pi fun j => (hsEquiv (V := V)).toLinearMap ∘ₗ commutatorMap (U j) ∘ₗ
      (hsEquiv (V := V)).symm.toLinearMap ∘ₗ Cᗮ.subtype
  have hL : ∀ (x : Cᗮ) j, L x j =
      hsEquiv (commutator (U j) (hsEquiv.symm (x : PiLp 2 (fun _ : Fin (finrank ℂ V) => V)))) :=
    fun _ _ => rfl
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hc : IsCommuting U
        (hsEquiv.symm (x : PiLp 2 (fun _ : Fin (finrank ℂ V) => V))) := by
      intro j v
      have e := congrFun hx j
      rw [hL, Pi.zero_apply, LinearEquiv.map_eq_zero_iff] at e
      have e2 := LinearMap.congr_fun e v
      rw [B0139.commutator, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at e2
      exact e2
    have hxC : (x : PiLp 2 (fun _ : Fin (finrank ℂ V) => V)) ∈ C :=
      ⟨_, hc, LinearEquiv.apply_symm_apply _ _⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal hxC x.2
    exact Subtype.ext (inner_self_eq_zero.1 h0)
  obtain ⟨K, hK, hA⟩ := L.exists_antilipschitzWith hker
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  refine ⟨1 / ((K : ℝ) ^ 2 * h), div_pos one_pos (mul_pos (pow_pos hK' 2) hh'), ?_⟩
  refine (cor_gap_iff_orthogonal U hh
    (div_pos one_pos (mul_pos (pow_pos hK' 2) hh')).le).2 fun T hT => ?_
  have hmem : hsEquiv T ∈ Cᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨X, hX, rfl⟩
    rw [LinearEquiv.coe_coe, inner_hsEquiv]
    exact hT X hX
  set x : Cᗮ := ⟨hsEquiv T, hmem⟩
  have hxv : (x : PiLp 2 (fun _ : Fin (finrank ℂ V) => V)) = hsEquiv T := rfl
  have h1 : ‖x‖ ≤ K * ‖L x‖ := by
    have := hA.le_mul_dist x 0
    rwa [dist_zero_right, map_zero, dist_zero_right] at this
  have h2 : ‖x‖ ^ 2 = hilbertSchmidtNormSq T := norm_hsEquiv_sq T
  have hS : 0 ≤ ∑ j, hilbertSchmidtNormSq (commutator (U j) T) :=
    Finset.sum_nonneg fun _ _ => hilbertSchmidtNormSq_nonneg _
  have h3 : ‖L x‖ ≤ Real.sqrt (∑ j, hilbertSchmidtNormSq (commutator (U j) T)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    rw [hL, hxv, LinearEquiv.symm_apply_apply]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_hsEquiv_sq]
    exact Finset.single_le_sum (f := fun j => hilbertSchmidtNormSq (commutator (U j) T))
      (fun _ _ => hilbertSchmidtNormSq_nonneg _) (Finset.mem_univ j)
  have h4 : ‖L x‖ ^ 2 ≤ ∑ j, hilbertSchmidtNormSq (commutator (U j) T) := by
    calc ‖L x‖ ^ 2 ≤ Real.sqrt (∑ j, hilbertSchmidtNormSq (commutator (U j) T)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = ∑ j, hilbertSchmidtNormSq (commutator (U j) T) := Real.sq_sqrt hS
  have hq : hilbertSchmidtNormSq T ≤
      (K : ℝ) ^ 2 * ∑ j, hilbertSchmidtNormSq (commutator (U j) T) := by
    rw [← h2]
    calc ‖x‖ ^ 2 ≤ ((K : ℝ) * ‖L x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (K : ℝ) ^ 2 * ‖L x‖ ^ 2 := by ring
      _ ≤ (K : ℝ) ^ 2 * ∑ j, hilbertSchmidtNormSq (commutator (U j) T) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have e : 1 / ((K : ℝ) ^ 2 * h) * h * hilbertSchmidtNormSq T =
      hilbertSchmidtNormSq T / (K : ℝ) ^ 2 := by
    have hK0 : (K : ℝ) ≠ 0 := hK'.ne'
    have hh0 : (h : ℝ) ≠ 0 := hh'.ne'
    field_simp
  rw [e, div_le_iff₀ (pow_pos hK' 2)]
  linarith

end

end P0048
