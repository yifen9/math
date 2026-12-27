module

public import P0048.Gap

@[expose] public section

namespace P0048

open Module Finset LinearMap B0139

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {h : ℕ}

def sumIsometry (A : E ≃ₗᵢ[ℂ] E) (B : F ≃ₗᵢ[ℂ] F) :
    WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (E × F) :=
  LinearEquiv.isometryOfInner
    ((WithLp.linearEquiv 2 ℂ (E × F)).trans
      ((A.toLinearEquiv.prodCongr B.toLinearEquiv).trans (WithLp.linearEquiv 2 ℂ (E × F)).symm))
    (fun x y => by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp [LinearIsometryEquiv.inner_map_map])

def sumFamily (A : Fin h → E ≃ₗᵢ[ℂ] E) (B : Fin h → F ≃ₗᵢ[ℂ] F) :
    Fin h → WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (E × F) :=
  fun j => sumIsometry (A j) (B j)

def sumFst : WithLp 2 (E × F) →ₗ[ℂ] E :=
  LinearMap.fst ℂ E F ∘ₗ (WithLp.linearEquiv 2 ℂ (E × F)).toLinearMap

def sumSnd : WithLp 2 (E × F) →ₗ[ℂ] F :=
  LinearMap.snd ℂ E F ∘ₗ (WithLp.linearEquiv 2 ℂ (E × F)).toLinearMap

def sumInl : E →ₗ[ℂ] WithLp 2 (E × F) :=
  (WithLp.linearEquiv 2 ℂ (E × F)).symm.toLinearMap ∘ₗ LinearMap.inl ℂ E F

def sumInr : F →ₗ[ℂ] WithLp 2 (E × F) :=
  (WithLp.linearEquiv 2 ℂ (E × F)).symm.toLinearMap ∘ₗ LinearMap.inr ℂ E F

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sumFamily_apply (A : Fin h → E ≃ₗᵢ[ℂ] E) (B : Fin h → F ≃ₗᵢ[ℂ] F) (j : Fin h) :
    sumFamily A B j = sumIsometry (A j) (B j) := rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sumFst_sumInl (v : E) : sumFst (sumInl (F := F) v) = v := rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sumSnd_sumInr (w : F) : sumSnd (sumInr (E := E) w) = w := rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sumFst_sumIsometry (A : E ≃ₗᵢ[ℂ] E) (B : F ≃ₗᵢ[ℂ] F) (x : WithLp 2 (E × F)) :
    sumFst (sumIsometry A B x) = A (sumFst x) := rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sumSnd_sumIsometry (A : E ≃ₗᵢ[ℂ] E) (B : F ≃ₗᵢ[ℂ] F) (x : WithLp 2 (E × F)) :
    sumSnd (sumIsometry A B x) = B (sumSnd x) := rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sumIsometry_inl (A : E ≃ₗᵢ[ℂ] E) (B : F ≃ₗᵢ[ℂ] F) (v : E) :
    sumIsometry A B (sumInl v) = sumInl (A v) := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext rfl (map_zero B)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sumIsometry_inr (A : E ≃ₗᵢ[ℂ] E) (B : F ≃ₗᵢ[ℂ] F) (w : F) :
    sumIsometry A B (sumInr w) = sumInr (B w) := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (map_zero A) rfl

theorem finrank_range_comp_comp_le {M₀ M₁ M₂ M₃ : Type*} [AddCommGroup M₀] [Module ℂ M₀]
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [FiniteDimensional ℂ M₂]
    [AddCommGroup M₃] [Module ℂ M₃] (f : M₂ →ₗ[ℂ] M₃) (g : M₁ →ₗ[ℂ] M₂) (k : M₀ →ₗ[ℂ] M₁) :
    finrank ℂ (LinearMap.range (f ∘ₗ g ∘ₗ k)) ≤ finrank ℂ (LinearMap.range g) := by
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le f _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range k g))

theorem cor_intertwiner (A : Fin h → E ≃ₗᵢ[ℂ] E) (B : Fin h → F ≃ₗᵢ[ℂ] F) {κ : ℝ}
    (hh : 0 < h) (hκ : 0 < κ) (hG : HasSpectralGap (sumFamily A B) κ) (X : E →ₗ[ℂ] F) :
    ∃ Z : E →ₗ[ℂ] F, (∀ j v, B j (Z v) = Z (A j v)) ∧
      (finrank ℂ (LinearMap.range (X - Z)) : ℝ) ≤ 4 / (κ * h) *
        ∑ j, (finrank ℂ (LinearMap.range
          ((B j).toLinearEquiv.toLinearMap ∘ₗ X - X ∘ₗ (A j).toLinearEquiv.toLinearMap)) : ℝ) := by
  have hκh : 0 < κ * h := mul_pos hκ (by exact_mod_cast hh)
  set X' : WithLp 2 (E × F) →ₗ[ℂ] WithLp 2 (E × F) := sumInr ∘ₗ X ∘ₗ sumFst with hX'
  obtain ⟨Z', hZ', hle⟩ := exists_commuting_rank_le (sumFamily A B) hh hκ hG X'
  refine ⟨sumSnd ∘ₗ Z' ∘ₗ sumInl, fun j v => ?_, ?_⟩
  · calc B j ((sumSnd ∘ₗ Z' ∘ₗ sumInl) v)
        = sumSnd (sumIsometry (A j) (B j) (Z' (sumInl v))) :=
          (sumSnd_sumIsometry (A j) (B j) _).symm
      _ = sumSnd (Z' (sumIsometry (A j) (B j) (sumInl v))) := congrArg sumSnd (hZ' j (sumInl v))
      _ = (sumSnd ∘ₗ Z' ∘ₗ sumInl) (A j v) := by
          rw [sumIsometry_inl, LinearMap.comp_apply, LinearMap.comp_apply]
  · have hXZ : X - sumSnd ∘ₗ Z' ∘ₗ sumInl = sumSnd ∘ₗ (X' - Z') ∘ₗ sumInl := by
      refine LinearMap.ext fun v => ?_
      simp only [hX', LinearMap.sub_apply, LinearMap.comp_apply, map_sub, sumFst_sumInl,
        sumSnd_sumInr]
    have hcomm : ∀ j, commutator (sumFamily A B j) X' = sumInr ∘ₗ
        ((B j).toLinearEquiv.toLinearMap ∘ₗ X - X ∘ₗ (A j).toLinearEquiv.toLinearMap) ∘ₗ
          sumFst := by
      intro j
      refine LinearMap.ext fun x => ?_
      simp only [hX', B0139.commutator, sumFamily_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, map_sub, sumIsometry_inr,
        sumFst_sumIsometry]
    have h1 : (finrank ℂ (LinearMap.range (X - sumSnd ∘ₗ Z' ∘ₗ sumInl)) : ℝ) ≤
        finrank ℂ (LinearMap.range (X' - Z')) := by
      rw [hXZ]
      exact_mod_cast finrank_range_comp_comp_le _ _ _
    have h2 : ∑ j, (finrank ℂ (LinearMap.range (commutator (sumFamily A B j) X')) : ℝ) ≤
        ∑ j, (finrank ℂ (LinearMap.range
          ((B j).toLinearEquiv.toLinearMap ∘ₗ X - X ∘ₗ (A j).toLinearEquiv.toLinearMap)) : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hcomm j]
      exact_mod_cast finrank_range_comp_comp_le _ _ _
    have h3 := mul_le_mul_of_nonneg_left h1 hκh.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hκh]
    linarith

theorem cor_intertwiner_disjoint (A : Fin h → E ≃ₗᵢ[ℂ] E) (B : Fin h → F ≃ₗᵢ[ℂ] F) {κ : ℝ}
    (hh : 0 < h) (hκ : 0 < κ) (hG : HasSpectralGap (sumFamily A B) κ)
    (hdis : ∀ Z : E →ₗ[ℂ] F, (∀ j v, B j (Z v) = Z (A j v)) → Z = 0) (X : E →ₗ[ℂ] F) :
    (finrank ℂ (LinearMap.range X) : ℝ) ≤ 4 / (κ * h) *
      ∑ j, (finrank ℂ (LinearMap.range
        ((B j).toLinearEquiv.toLinearMap ∘ₗ X - X ∘ₗ (A j).toLinearEquiv.toLinearMap)) : ℝ) := by
  obtain ⟨Z, hZ, hle⟩ := cor_intertwiner A B hh hκ hG X
  rw [hdis Z hZ, sub_zero] at hle
  exact hle

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem intertwining_of_closure {G : Type*} [Group G] (π : G →* (E ≃ₗᵢ[ℂ] E))
    (ρ : G →* (F ≃ₗᵢ[ℂ] F)) (s : Fin h → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (Z : E →ₗ[ℂ] F) (hZ : ∀ j v, ρ (s j) (Z v) = Z (π (s j) v)) (g : G) (v : E) :
    ρ g (Z v) = Z (π g v) := by
  have hg : g ∈ Subgroup.closure (Set.range s) := by
    rw [hs]
    exact Subgroup.mem_top g
  revert v
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hZ j
  | one =>
    intro v
    simp
  | mul x y _ _ hx hy =>
    intro v
    simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [hy, hx]
  | inv x _ hx =>
    intro v
    rw [map_inv, LinearIsometryEquiv.coe_inv, map_inv, LinearIsometryEquiv.coe_inv]
    apply (ρ x).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hx, LinearIsometryEquiv.apply_symm_apply]

theorem cor_intertwiner_group {G : Type*} [Group G] (π : G →* (E ≃ₗᵢ[ℂ] E))
    (ρ : G →* (F ≃ₗᵢ[ℂ] F)) (s : Fin h → G) (hs : Subgroup.closure (Set.range s) = ⊤) {κ : ℝ}
    (hh : 0 < h) (hκ : 0 < κ)
    (hG : HasSpectralGap (sumFamily (fun j => π (s j)) (fun j => ρ (s j))) κ) (X : E →ₗ[ℂ] F) :
    ∃ Z : E →ₗ[ℂ] F, (∀ g v, ρ g (Z v) = Z (π g v)) ∧
      (finrank ℂ (LinearMap.range (X - Z)) : ℝ) ≤ 4 / (κ * h) *
        ∑ j, (finrank ℂ (LinearMap.range ((ρ (s j)).toLinearEquiv.toLinearMap ∘ₗ X -
          X ∘ₗ (π (s j)).toLinearEquiv.toLinearMap)) : ℝ) := by
  obtain ⟨Z, hZ, hle⟩ := cor_intertwiner _ _ hh hκ hG X
  exact ⟨Z, intertwining_of_closure π ρ s hs Z hZ, hle⟩

theorem intertwiner_eq_zero (A : Fin h → E ≃ₗᵢ[ℂ] E) (B : Fin h → F ≃ₗᵢ[ℂ] F)
    (hno : ∀ (Y : Submodule ℂ E) (hY : IsInvariantUnder A Y), Y ≠ ⊥ →
      (∀ Y', IsInvariantUnder A Y' → Y' ≤ Y → Y' = ⊥ ∨ Y' = Y) →
      ∀ (Y' : Submodule ℂ F) (hY' : IsInvariantUnder B Y') (e : Y ≃ₗ[ℂ] Y'),
        ¬ ∀ j y, e (restrictFamily A hY j y) = restrictFamily B hY' j (e y))
    (Z : E →ₗ[ℂ] F) (hZ : ∀ j v, B j (Z v) = Z (A j v)) : Z = 0 := by
  classical
  by_contra hZ0
  have hK : IsInvariantUnder A (LinearMap.ker Z) := fun j v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← hZ j, hv, map_zero]
  have hKo : IsInvariantUnder A (LinearMap.ker Z)ᗮ := hK.orthogonal
  have hKne : (LinearMap.ker Z)ᗮ ≠ ⊥ := by
    intro h0
    rw [Submodule.orthogonal_eq_bot_iff] at h0
    exact hZ0 (LinearMap.ker_eq_top.1 h0)
  have hex : ∃ n, ∃ Y : Submodule ℂ E, IsInvariantUnder A Y ∧ Y ≤ (LinearMap.ker Z)ᗮ ∧
      Y ≠ ⊥ ∧ finrank ℂ Y = n :=
    ⟨_, _, hKo, le_rfl, hKne, rfl⟩
  obtain ⟨Y, hY, hYK, hY0, hYn⟩ := Nat.find_spec hex
  have hmin : ∀ Y', IsInvariantUnder A Y' → Y' ≤ Y → Y' = ⊥ ∨ Y' = Y := by
    intro Y' hY' hle
    by_cases h0 : Y' = ⊥
    · exact Or.inl h0
    · right
      exact Submodule.eq_of_le_of_finrank_le hle
        (hYn.trans_le (Nat.find_min' hex ⟨Y', hY', hle.trans hYK, h0, rfl⟩))
  have hinj : Function.Injective (Z ∘ₗ Y.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact Subtype.ext (Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _
      (LinearMap.mem_ker.2 hy) (hYK y.2))
  have hR : IsInvariantUnder B (LinearMap.range (Z ∘ₗ Y.subtype)) := by
    rintro j _ ⟨y, rfl⟩
    exact ⟨⟨A j y, hY j y y.2⟩, by simp [hZ j]⟩
  exact hno Y hY hY0 hmin _ hR (LinearEquiv.ofInjective _ hinj) fun j y => by
    apply Subtype.ext
    simp only [LinearEquiv.ofInjective_apply, restrictFamily_apply, LinearMap.comp_apply,
      Submodule.subtype_apply]
    exact (hZ j y).symm

theorem cor_intertwiner_no_common (A : Fin h → E ≃ₗᵢ[ℂ] E) (B : Fin h → F ≃ₗᵢ[ℂ] F) {κ : ℝ}
    (hh : 0 < h) (hκ : 0 < κ) (hG : HasSpectralGap (sumFamily A B) κ)
    (hno : ∀ (Y : Submodule ℂ E) (hY : IsInvariantUnder A Y), Y ≠ ⊥ →
      (∀ Y', IsInvariantUnder A Y' → Y' ≤ Y → Y' = ⊥ ∨ Y' = Y) →
      ∀ (Y' : Submodule ℂ F) (hY' : IsInvariantUnder B Y') (e : Y ≃ₗ[ℂ] Y'),
        ¬ ∀ j y, e (restrictFamily A hY j y) = restrictFamily B hY' j (e y))
    (X : E →ₗ[ℂ] F) :
    (finrank ℂ (LinearMap.range X) : ℝ) ≤ 4 / (κ * h) *
      ∑ j, (finrank ℂ (LinearMap.range
        ((B j).toLinearEquiv.toLinearMap ∘ₗ X - X ∘ₗ (A j).toLinearEquiv.toLinearMap)) : ℝ) :=
  cor_intertwiner_disjoint A B hh hκ hG (intertwiner_eq_zero A B hno) X

end

end P0048
