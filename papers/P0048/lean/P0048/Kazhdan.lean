module

public import P0048.Intertwiner
public import GroupApproximation.Kazhdan.KazhdanFixedSpace

@[expose] public section

namespace P0048

open Module Finset LinearMap B0139 GroupApproximation

universe u v

noncomputable section

theorem exists_moved_of_kazhdan {G : Type u} [Group G] {Q : Finset G} {α : ℝ}
    (hQ : IsKazhdanPair.{u, v} G Q α) {P : Type v} [NormedAddCommGroup P]
    [InnerProductSpace ℂ P] [FiniteDimensional ℂ P] (Φ : G →* (P ≃ₗᵢ[ℂ] P)) (x : P)
    (hx : ∀ y : P, (∀ g, Φ g y = y) → inner ℂ y x = 0) (hx0 : x ≠ 0) :
    ∃ q ∈ Q, α * ‖x‖ ≤ ‖Φ q x - x‖ := by
  let _ : InnerProductSpace ℝ P := InnerProductSpace.complexToReal
  have : CompleteSpace P := FiniteDimensional.completeSpace ℂ P
  let ρ : G →* (P ≃ₗᵢ[ℝ] P) :=
    { toFun := fun g =>
        { toFun := Φ g
          invFun := (Φ g).symm
          map_add' := map_add (Φ g)
          map_smul' := fun r y => map_smul (Φ g) (algebraMap ℝ ℂ r) y
          left_inv := (Φ g).symm_apply_apply
          right_inv := (Φ g).apply_symm_apply
          norm_map' := (Φ g).norm_map }
      map_one' := by
        ext y
        show Φ 1 y = y
        simp
      map_mul' := fun a b => by
        ext y
        show Φ (a * b) y = Φ a (Φ b y)
        simp }
  have : CompleteSpace (KazhdanFixedSpace.movingSubspace ρ) :=
    (Submodule.isClosed_orthogonal (KazhdanFixedSpace.fixedSubspace ρ ⊤)).completeSpace_coe
  have hxm : x ∈ KazhdanFixedSpace.movingSubspace ρ := by
    show x ∈ (KazhdanFixedSpace.fixedSubspace ρ ⊤)ᗮ
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [KazhdanFixedSpace.mem_fixedSubspace_iff] at hy
    have h0 := hx y fun g => hy g (Subgroup.mem_top g)
    show RCLike.re (inner ℂ y x) = 0
    rw [h0, map_zero]
  obtain ⟨q, hq, hmove⟩ := hQ.exists_moved_mul_norm_of_noInvariant
    (KazhdanFixedSpace.movingRepresentation ρ)
    (KazhdanFixedSpace.movingRepresentation_hasNoInvariantVectors ρ) ⟨x, hxm⟩
    (fun h0 => hx0 (congrArg Subtype.val h0))
  exact ⟨q, hq, hmove⟩

theorem fixed_of_kazhdan {G : Type u} [Group G] {Q : Finset G} {α : ℝ}
    (hQ : IsKazhdanPair.{u, v} G Q α) {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (x : E)
    (hx : ∀ q ∈ Q, ρ q x = x) : ∀ g, ρ g x = x := by
  set F := KazhdanFixedSpace.fixedSubspace ρ ⊤
  have : CompleteSpace F := (KazhdanFixedSpace.isClosed_fixedSubspace ρ ⊤).completeSpace_coe
  have hP : ∀ g, ρ g (F.starProjection x) = F.starProjection x := fun g =>
    (KazhdanFixedSpace.mem_fixedSubspace_iff ρ ⊤ _).1 (F.starProjection_apply_mem x) g
      (Subgroup.mem_top g)
  have : CompleteSpace (KazhdanFixedSpace.movingSubspace ρ) :=
    (Submodule.isClosed_orthogonal F).completeSpace_coe
  have hym : x - F.starProjection x ∈ KazhdanFixedSpace.movingSubspace ρ :=
    Submodule.sub_starProjection_mem_orthogonal (K := F) x
  have hy0 : x - F.starProjection x = 0 := by
    by_contra hne
    have hne' : (⟨_, hym⟩ : KazhdanFixedSpace.movingSubspace ρ) ≠ 0 :=
      fun h0 => hne (congrArg Subtype.val h0)
    obtain ⟨q, hq, hmove⟩ := hQ.exists_moved_mul_norm_of_noInvariant
      (KazhdanFixedSpace.movingRepresentation ρ)
      (KazhdanFixedSpace.movingRepresentation_hasNoInvariantVectors ρ) _ hne'
    have e : KazhdanFixedSpace.movingRepresentation ρ q ⟨_, hym⟩ - ⟨_, hym⟩ = 0 := by
      apply Subtype.ext
      simp [map_sub, hx q hq, hP q]
    rw [e, norm_zero] at hmove
    have hpos : 0 < ‖(⟨_, hym⟩ : KazhdanFixedSpace.movingSubspace ρ)‖ := norm_pos_iff.2 hne'
    have := mul_pos hQ.1 hpos
    linarith
  intro g
  have hxP : x = F.starProjection x := sub_eq_zero.1 hy0
  rw [hxP]
  exact hP g

theorem fixed_of_kazhdan_complex {G : Type u} [Group G] {Q : Finset G} {α : ℝ}
    (hQ : IsKazhdanPair.{u, v} G Q α) {P : Type v} [NormedAddCommGroup P]
    [InnerProductSpace ℂ P] [FiniteDimensional ℂ P] (Φ : G →* (P ≃ₗᵢ[ℂ] P)) (x : P)
    (hx : ∀ q ∈ Q, Φ q x = x) : ∀ g, Φ g x = x := by
  let _ : InnerProductSpace ℝ P := InnerProductSpace.complexToReal
  have : CompleteSpace P := FiniteDimensional.completeSpace ℂ P
  let ρ : G →* (P ≃ₗᵢ[ℝ] P) :=
    { toFun := fun g =>
        { toFun := Φ g
          invFun := (Φ g).symm
          map_add' := map_add (Φ g)
          map_smul' := fun r y => map_smul (Φ g) (algebraMap ℝ ℂ r) y
          left_inv := (Φ g).symm_apply_apply
          right_inv := (Φ g).apply_symm_apply
          norm_map' := (Φ g).norm_map }
      map_one' := by
        ext y
        show Φ 1 y = y
        simp
      map_mul' := fun a b => by
        ext y
        show Φ (a * b) y = Φ a (Φ b y)
        simp }
  exact fixed_of_kazhdan hQ ρ x hx

section Conjugation

variable {G : Type u} [Group G] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem inv_apply_apply (U : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (v : V) : U g⁻¹ (U g v) = v := by
  rw [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]

omit [FiniteDimensional ℂ V] in
theorem apply_inv_apply (U : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (v : V) : U g (U g⁻¹ v) = v := by
  rw [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]

def conjEquiv (U : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) : (V →ₗ[ℂ] V) ≃ₗ[ℂ] (V →ₗ[ℂ] V) where
  toFun T := (U g).toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ (U g⁻¹).toLinearEquiv.toLinearMap
  invFun T := (U g⁻¹).toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ (U g).toLinearEquiv.toLinearMap
  map_add' S T := by
    refine LinearMap.ext fun w => ?_
    simp
  map_smul' c T := by
    refine LinearMap.ext fun w => ?_
    simp
  left_inv T := by
    refine LinearMap.ext fun w => ?_
    simp
  right_inv T := by
    refine LinearMap.ext fun w => ?_
    simp

omit [FiniteDimensional ℂ V] in
theorem conjEquiv_apply (U : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (T : V →ₗ[ℂ] V) (w : V) :
    conjEquiv U g T w = U g (T (U g⁻¹ w)) := rfl

omit [FiniteDimensional ℂ V] in
theorem conjEquiv_eq (U : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (T : V →ₗ[ℂ] V) :
    conjEquiv U g T =
      (U g).toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ (U g).symm.toLinearEquiv.toLinearMap := by
  refine LinearMap.ext fun w => ?_
  rw [conjEquiv_apply, map_inv, LinearIsometryEquiv.coe_inv]
  rfl

omit [FiniteDimensional ℂ V] in
theorem conjEquiv_one (U : G →* (V ≃ₗᵢ[ℂ] V)) (T : V →ₗ[ℂ] V) : conjEquiv U 1 T = T := by
  refine LinearMap.ext fun w => ?_
  simp only [conjEquiv_apply, inv_one, map_one, LinearIsometryEquiv.coe_one, id_eq]

omit [FiniteDimensional ℂ V] in
theorem conjEquiv_mul (U : G →* (V ≃ₗᵢ[ℂ] V)) (a b : G) (T : V →ₗ[ℂ] V) :
    conjEquiv U (a * b) T = conjEquiv U a (conjEquiv U b T) := by
  refine LinearMap.ext fun w => ?_
  simp only [conjEquiv_apply, mul_inv_rev, map_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply]

theorem hilbertSchmidtNormSq_conjEquiv (U : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (T : V →ₗ[ℂ] V) :
    hilbertSchmidtNormSq (conjEquiv U g T) = hilbertSchmidtNormSq T := by
  rw [conjEquiv_eq,
    hilbertSchmidtNormSq_comp_left (U g).toLinearEquiv.toLinearMap (fun w => (U g).norm_map w),
    hilbertSchmidtNormSq_comp_isometryEquiv]

theorem hilbertSchmidtEmbedding_injective :
    Function.Injective (hilbertSchmidtEmbedding (V := V)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro T hT
  apply hilbertSchmidtNormSq_eq_zero
  rw [← norm_hilbertSchmidtEmbedding_sq, hT]
  simp

theorem hilbertSchmidtEmbedding_surjective :
    Function.Surjective (hilbertSchmidtEmbedding (V := V)) := by
  intro x
  refine ⟨(stdOrthonormalBasis ℂ V).toBasis.constr ℂ fun i => x i, PiLp.ext fun i => ?_⟩
  rw [hilbertSchmidtEmbedding_apply, ← OrthonormalBasis.coe_toBasis, Basis.constr_basis]

def hsEquiv : (V →ₗ[ℂ] V) ≃ₗ[ℂ] PiLp 2 (fun _ : Fin (finrank ℂ V) => V) :=
  LinearEquiv.ofBijective hilbertSchmidtEmbedding
    ⟨hilbertSchmidtEmbedding_injective, hilbertSchmidtEmbedding_surjective⟩

theorem hsEquiv_apply (T : V →ₗ[ℂ] V) : hsEquiv T = hilbertSchmidtEmbedding T := rfl

theorem norm_hsEquiv_sq (T : V →ₗ[ℂ] V) : ‖hsEquiv T‖ ^ 2 = hilbertSchmidtNormSq T := by
  rw [hsEquiv_apply, norm_hilbertSchmidtEmbedding_sq]

theorem inner_hsEquiv (S T : V →ₗ[ℂ] V) :
    inner ℂ (hsEquiv S) (hsEquiv T) = hilbertSchmidtInner S T :=
  inner_hilbertSchmidtEmbedding S T

def conjAction (U : G →* (V ≃ₗᵢ[ℂ] V)) :
    G →* (PiLp 2 (fun _ : Fin (finrank ℂ V) => V) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin (finrank ℂ V) => V)) where
  toFun g :=
    { toLinearEquiv := hsEquiv.symm.trans ((conjEquiv U g).trans hsEquiv)
      norm_map' := fun x => by
        refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
        show ‖hsEquiv (conjEquiv U g (hsEquiv.symm x))‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_hsEquiv_sq, hilbertSchmidtNormSq_conjEquiv, ← norm_hsEquiv_sq,
          LinearEquiv.apply_symm_apply] }
  map_one' := by
    refine LinearIsometryEquiv.ext fun x => ?_
    show hsEquiv (conjEquiv U 1 (hsEquiv.symm x)) = x
    rw [conjEquiv_one, LinearEquiv.apply_symm_apply]
  map_mul' a b := by
    refine LinearIsometryEquiv.ext fun x => ?_
    show hsEquiv (conjEquiv U (a * b) (hsEquiv.symm x)) =
      hsEquiv (conjEquiv U a (hsEquiv.symm (hsEquiv (conjEquiv U b (hsEquiv.symm x)))))
    rw [LinearEquiv.symm_apply_apply, conjEquiv_mul]

theorem conjAction_hsEquiv (U : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (T : V →ₗ[ℂ] V) :
    conjAction U g (hsEquiv T) = hsEquiv (conjEquiv U g T) := by
  show hsEquiv (conjEquiv U g (hsEquiv.symm (hsEquiv T))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem cor_kazhdan_gap {Q : Finset G} {α : ℝ} (hQ : IsKazhdanPair.{u, v} G Q α)
    (U : G →* (V ≃ₗᵢ[ℂ] V)) {h : ℕ} (hh : 0 < h) (s : Fin h → G)
    (hs : ∀ q ∈ Q, ∃ j, s j = q) :
    HasSpectralGap (fun j => U (s j)) (α ^ 2 / h) := by
  refine cor_gap_of_displacement _ hh fun T hT hT0 => ?_
  have hα : 0 ≤ α := hQ.1.le
  have hx : ∀ y, (∀ g, conjAction U g y = y) → inner ℂ y (hsEquiv T) = 0 := by
    intro y hy
    obtain ⟨S, rfl⟩ := (hsEquiv (V := V)).surjective y
    have hS : IsCommuting (fun j => U (s j)) S := by
      intro j w
      have e := hy (s j)
      rw [conjAction_hsEquiv] at e
      have e2 := LinearMap.congr_fun (hsEquiv.injective e) (U (s j) w)
      rw [conjEquiv_apply, inv_apply_apply] at e2
      exact e2
    rw [inner_hsEquiv]
    exact hT S hS
  obtain ⟨q, hq, hmove⟩ := exists_moved_of_kazhdan hQ (conjAction U) (hsEquiv T) hx
    ((LinearEquiv.map_ne_zero_iff _).2 hT0)
  obtain ⟨j, rfl⟩ := hs q hq
  refine ⟨j, ?_⟩
  rw [conjAction_hsEquiv, ← map_sub] at hmove
  have h2 := pow_le_pow_left₀ (mul_nonneg hα (norm_nonneg _)) hmove 2
  rw [mul_pow, norm_hsEquiv_sq, norm_hsEquiv_sq, conjEquiv_eq] at h2
  exact h2

end Conjugation

section Representations

variable {G : Type u} [Group G] {E F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem sum_ext {x y : WithLp 2 (E × F)} (h1 : sumFst x = sumFst y) (h2 : sumSnd x = sumSnd y) :
    x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

def sumRep (π : G →* (E ≃ₗᵢ[ℂ] E)) (ρ : G →* (F ≃ₗᵢ[ℂ] F)) :
    G →* (WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (E × F)) where
  toFun g := sumIsometry (π g) (ρ g)
  map_one' := by
    refine LinearIsometryEquiv.ext fun x => ?_
    apply sum_ext
    · simp [sumFst_sumIsometry]
    · simp [sumSnd_sumIsometry]
  map_mul' a b := by
    refine LinearIsometryEquiv.ext fun x => ?_
    apply sum_ext
    · simp [sumFst_sumIsometry]
    · simp [sumSnd_sumIsometry]

theorem cor_kazhdan {Q : Finset G} {α : ℝ} (hQ : IsKazhdanPair.{u, v} G Q α) {h : ℕ}
    (hh : 0 < h) (s : Fin h → G) (hs : ∀ q ∈ Q, ∃ j, s j = q) (U : G →* (E ≃ₗᵢ[ℂ] E)) :
    HasSpectralGap (fun j => U (s j)) (α ^ 2 / h) ∧
    (∀ W : Submodule ℂ E, ∃ Y, IsInvariantUnder (fun j => U (s j)) Y ∧
      subspaceDistance W Y ≤ 2 / α ^ 2 * mapDefect (fun j => U (s j)) W) ∧
    ∀ W : Submodule ℂ E, (∀ Y, IsInvariantUnder (fun j => U (s j)) Y →
        finrank ℂ E * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ W * finrank ℂ Y) →
      α ^ 2 * finrank ℂ W * ((finrank ℂ E : ℝ) - finrank ℂ W) ≤
        finrank ℂ E * mapDefect (fun j => U (s j)) W := by
  have hα := hQ.1
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hG := cor_kazhdan_gap hQ U hh s hs
  have hκ : 0 < α ^ 2 / h := div_pos (pow_pos hα 2) hh'
  refine ⟨hG, fun W => ?_, fun W hW => ?_⟩
  · obtain ⟨Y, hY, -, hYd⟩ := (invariant_subspace_approximation _ hh hκ hG _ ⊤
      (isInvariantUnder_top _) rfl W le_top).2
    refine ⟨Y, hY, ?_⟩
    rw [div_mul_cancel₀ _ hh'.ne'] at hYd
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα 2)]
    linarith
  · have := semistable_mapDefect _ hh hκ hG W hW
    rwa [div_mul_cancel₀ _ hh'.ne'] at this

theorem cor_kazhdan_intertwiner {Q : Finset G} {α : ℝ} (hQ : IsKazhdanPair.{u, v} G Q α)
    {h : ℕ} (hh : 0 < h) (s : Fin h → G) (hs : ∀ q ∈ Q, ∃ j, s j = q)
    (hgen : Subgroup.closure (Set.range s) = ⊤) (π : G →* (E ≃ₗᵢ[ℂ] E))
    (ρ : G →* (F ≃ₗᵢ[ℂ] F)) (X : E →ₗ[ℂ] F) :
    ∃ Z : E →ₗ[ℂ] F, (∀ g v, ρ g (Z v) = Z (π g v)) ∧
      (finrank ℂ (LinearMap.range (X - Z)) : ℝ) ≤ 4 / α ^ 2 *
        ∑ j, (finrank ℂ (LinearMap.range ((ρ (s j)).toLinearEquiv.toLinearMap ∘ₗ X -
          X ∘ₗ (π (s j)).toLinearEquiv.toLinearMap)) : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hκ : 0 < α ^ 2 / h := div_pos (pow_pos hQ.1 2) hh'
  have hG : HasSpectralGap (sumFamily (fun j => π (s j)) (fun j => ρ (s j))) (α ^ 2 / h) :=
    cor_kazhdan_gap hQ (sumRep π ρ) hh s hs
  obtain ⟨Z, hZ, hle⟩ := cor_intertwiner_group π ρ s hgen hh hκ hG X
  rw [div_mul_cancel₀ _ hh'.ne'] at hle
  exact ⟨Z, hZ, hle⟩

theorem cor_kazhdan_disjoint {Q : Finset G} {α : ℝ} (hQ : IsKazhdanPair.{u, v} G Q α)
    {h : ℕ} (hh : 0 < h) (s : Fin h → G) (hs : ∀ q ∈ Q, ∃ j, s j = q)
    (hgen : Subgroup.closure (Set.range s) = ⊤) (π : G →* (E ≃ₗᵢ[ℂ] E))
    (ρ : G →* (F ≃ₗᵢ[ℂ] F)) (hdis : ∀ Z : E →ₗ[ℂ] F, (∀ g v, ρ g (Z v) = Z (π g v)) → Z = 0)
    (X : E →ₗ[ℂ] F) :
    (finrank ℂ (LinearMap.range X) : ℝ) ≤ 4 / α ^ 2 *
      ∑ j, (finrank ℂ (LinearMap.range ((ρ (s j)).toLinearEquiv.toLinearMap ∘ₗ X -
        X ∘ₗ (π (s j)).toLinearEquiv.toLinearMap)) : ℝ) := by
  obtain ⟨Z, hZ, hle⟩ := cor_kazhdan_intertwiner hQ hh s hs hgen π ρ X
  rwa [hdis Z hZ, sub_zero] at hle

theorem intertwining_of_kazhdan {Q : Finset G} {α : ℝ} (hQ : IsKazhdanPair.{u, v} G Q α)
    {h : ℕ} (s : Fin h → G) (hs : ∀ q ∈ Q, ∃ j, s j = q) (π : G →* (E ≃ₗᵢ[ℂ] E))
    (ρ : G →* (F ≃ₗᵢ[ℂ] F)) (Z : E →ₗ[ℂ] F) (hZ : ∀ j v, ρ (s j) (Z v) = Z (π (s j) v)) :
    ∀ g v, ρ g (Z v) = Z (π g v) := by
  set T : WithLp 2 (E × F) →ₗ[ℂ] WithLp 2 (E × F) := sumInr ∘ₗ Z ∘ₗ sumFst
  have hT : ∀ q ∈ Q, conjEquiv (sumRep π ρ) q T = T := by
    intro q hq
    obtain ⟨j, rfl⟩ := hs q hq
    refine LinearMap.ext fun w => ?_
    rw [conjEquiv_apply]
    show sumIsometry (π (s j)) (ρ (s j))
        (sumInr (Z (sumFst (sumIsometry (π (s j)⁻¹) (ρ (s j)⁻¹) w)))) = sumInr (Z (sumFst w))
    rw [sumIsometry_inr, sumFst_sumIsometry, hZ j, apply_inv_apply]
  have hfix := fixed_of_kazhdan_complex hQ (conjAction (sumRep π ρ)) (hsEquiv T)
    (fun q hq => by rw [conjAction_hsEquiv, hT q hq])
  intro g v
  have e1 : conjEquiv (sumRep π ρ) g T = T :=
    hsEquiv.injective (by rw [← conjAction_hsEquiv]; exact hfix g)
  have e2 := LinearMap.congr_fun e1 (sumRep π ρ g (sumInl v))
  rw [conjEquiv_apply, inv_apply_apply] at e2
  have e3 := congrArg sumSnd e2
  change sumSnd (sumIsometry (π g) (ρ g) (sumInr (Z (sumFst (sumInl v))))) =
    sumSnd (sumInr (Z (sumFst (sumIsometry (π g) (ρ g) (sumInl v))))) at e3
  rw [sumIsometry_inr, sumSnd_sumInr, sumSnd_sumInr, sumFst_sumInl, sumIsometry_inl,
    sumFst_sumInl] at e3
  exact e3

theorem cor_kazhdan_intertwiner_of_mem {Q : Finset G} {α : ℝ}
    (hQ : IsKazhdanPair.{u, v} G Q α) {h : ℕ} (hh : 0 < h) (s : Fin h → G)
    (hs : ∀ q ∈ Q, ∃ j, s j = q) (π : G →* (E ≃ₗᵢ[ℂ] E)) (ρ : G →* (F ≃ₗᵢ[ℂ] F))
    (X : E →ₗ[ℂ] F) :
    ∃ Z : E →ₗ[ℂ] F, (∀ g v, ρ g (Z v) = Z (π g v)) ∧
      (finrank ℂ (LinearMap.range (X - Z)) : ℝ) ≤ 4 / α ^ 2 *
        ∑ j, (finrank ℂ (LinearMap.range ((ρ (s j)).toLinearEquiv.toLinearMap ∘ₗ X -
          X ∘ₗ (π (s j)).toLinearEquiv.toLinearMap)) : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hκ : 0 < α ^ 2 / h := div_pos (pow_pos hQ.1 2) hh'
  have hG : HasSpectralGap (sumFamily (fun j => π (s j)) (fun j => ρ (s j))) (α ^ 2 / h) :=
    cor_kazhdan_gap hQ (sumRep π ρ) hh s hs
  obtain ⟨Z, hZ, hle⟩ := cor_intertwiner _ _ hh hκ hG X
  rw [div_mul_cancel₀ _ hh'.ne'] at hle
  exact ⟨Z, intertwining_of_kazhdan hQ s hs π ρ Z hZ, hle⟩

theorem cor_kazhdan_disjoint_of_mem {Q : Finset G} {α : ℝ}
    (hQ : IsKazhdanPair.{u, v} G Q α) {h : ℕ} (hh : 0 < h) (s : Fin h → G)
    (hs : ∀ q ∈ Q, ∃ j, s j = q) (π : G →* (E ≃ₗᵢ[ℂ] E)) (ρ : G →* (F ≃ₗᵢ[ℂ] F))
    (hdis : ∀ Z : E →ₗ[ℂ] F, (∀ g v, ρ g (Z v) = Z (π g v)) → Z = 0) (X : E →ₗ[ℂ] F) :
    (finrank ℂ (LinearMap.range X) : ℝ) ≤ 4 / α ^ 2 *
      ∑ j, (finrank ℂ (LinearMap.range ((ρ (s j)).toLinearEquiv.toLinearMap ∘ₗ X -
        X ∘ₗ (π (s j)).toLinearEquiv.toLinearMap)) : ℝ) := by
  obtain ⟨Z, hZ, hle⟩ := cor_kazhdan_intertwiner_of_mem hQ hh s hs π ρ X
  rwa [hdis Z hZ, sub_zero] at hle

theorem cor_kazhdan_invariant {Q : Finset G} {α : ℝ} (hQ : IsKazhdanPair.{u, v} G Q α)
    {h : ℕ} (hh : 0 < h) (s : Fin h → G) (hs : ∀ q ∈ Q, ∃ j, s j = q)
    (U : G →* (E ≃ₗᵢ[ℂ] E)) (W : Submodule ℂ E) :
    ∃ Y : Submodule ℂ E, (∀ g v, v ∈ Y → U g v ∈ Y) ∧
      subspaceDistance W Y ≤ 2 / α ^ 2 * mapDefect (fun j => U (s j)) W := by
  obtain ⟨-, hb, -⟩ := cor_kazhdan hQ hh s hs U
  obtain ⟨Y, hY, hd⟩ := hb W
  refine ⟨Y, fun g v hv => ?_, hd⟩
  have hP := hY.isCommuting_projectionOnto
  have hfix := fixed_of_kazhdan_complex hQ (conjAction U) (hsEquiv (projectionOnto Y))
    (fun q hq => by
      obtain ⟨j, rfl⟩ := hs q hq
      rw [conjAction_hsEquiv]
      congr 1
      refine LinearMap.ext fun w => ?_
      rw [conjEquiv_apply]
      exact (hP j _).trans (congrArg (projectionOnto Y) (apply_inv_apply U (s j) w)))
  have e1 : conjEquiv U g (projectionOnto Y) = projectionOnto Y :=
    hsEquiv.injective (by rw [← conjAction_hsEquiv]; exact hfix g)
  have e2 := LinearMap.congr_fun e1 (U g v)
  rw [conjEquiv_apply, inv_apply_apply, projectionOnto_eq_self Y hv] at e2
  rw [e2]
  exact projectionOnto_apply_mem Y _

end Representations

end

end P0048
