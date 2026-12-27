module

public import B0096

@[expose] public section

namespace P0037

noncomputable section

open B0096 Finsupp CategoryTheory PrecubicalSet

section Transfer

variable {k : Type*} [Field k]

theorem fd_of_nonempty {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (h : Nonempty (V ≃ₗ[k] W)) (hV : FiniteDimensional k V) : FiniteDimensional k W :=
  h.some.finiteDimensional

theorem fd_of_nonempty' {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (h : Nonempty (V ≃ₗ[k] W)) (hW : FiniteDimensional k W) : FiniteDimensional k V :=
  h.some.symm.finiteDimensional

theorem fd_quotient_codRestrict {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (f : M →ₗ[k] N) (Z : Submodule k N) (hf : ∀ x, f x ∈ Z)
    (h : FiniteDimensional k (Z.map (LinearMap.range f).mkQ)) :
    FiniteDimensional k (Z ⧸ LinearMap.range (f.codRestrict Z hf)) := by
  let φ := (LinearMap.range f).mkQ ∘ₗ Z.subtype
  have hker : LinearMap.ker φ = LinearMap.range (f.codRestrict Z hf) := by
    ext ⟨z, hz⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  have hrange : LinearMap.range φ = Z.map (LinearMap.range f).mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact fd_of_nonempty' ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))⟩ h

end Transfer

abbrev homologyOf {k : Type*} [Field k] {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    [∀ n, Module k (C n)] (d : ∀ n, C (n + 1) →ₗ[k] C n) (n : ℕ) :
    Submodule k (C n ⧸ LinearMap.range (d n)) :=
  (cycles d n).map (LinearMap.range (d n)).mkQ

section Homotopy

variable {k : Type*} [Field k] {C C' : ℕ → Type*} [∀ n, AddCommGroup (C n)]
  [∀ n, Module k (C n)] [∀ n, AddCommGroup (C' n)] [∀ n, Module k (C' n)]
  {d : ∀ n, C (n + 1) →ₗ[k] C n} {d' : ∀ n, C' (n + 1) →ₗ[k] C' n}

theorem homologyEquiv_of_homotopyEquiv {κ : ∀ n, C n →ₗ[k] C' n} {μ : ∀ n, C' n →ₗ[k] C n}
    (hκ : IsChainMap d d' κ) (hμ : IsChainMap d' d μ) {D : ∀ n, C n →ₗ[k] C (n + 1)}
    {D' : ∀ n, C' n →ₗ[k] C' (n + 1)}
    (hD : IsChainHomotopy d d (fun n => (μ n).comp (κ n)) (fun _ => LinearMap.id) D)
    (hD' : IsChainHomotopy d' d' (fun n => (κ n).comp (μ n)) (fun _ => LinearMap.id) D')
    (n : ℕ) : Nonempty (homologyOf d n ≃ₗ[k] homologyOf d' n) :=
  ⟨LinearEquiv.ofLinearMap (hκ.homologyMap n) (hμ.homologyMap n)
    (homologyMap_comp_eq_id hμ hκ hD' n) (homologyMap_comp_eq_id hκ hμ hD n)⟩

theorem homologyEquiv_of_linearEquiv (e : ∀ n, C n ≃ₗ[k] C' n)
    (he : ∀ n (x : C (n + 1)), e n (d n x) = d' n (e (n + 1) x)) (n : ℕ) :
    Nonempty (homologyOf d n ≃ₗ[k] homologyOf d' n) := by
  have hκ : IsChainMap d d' fun n => (e n).toLinearMap := fun n =>
    LinearMap.ext fun x => he n x
  have hμ : IsChainMap d' d fun n => (e n).symm.toLinearMap := fun n =>
    LinearMap.ext fun y => by
      have h := he n ((e (n + 1)).symm y)
      rw [LinearEquiv.apply_symm_apply] at h
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ← h,
        LinearEquiv.symm_apply_apply]
  refine homologyEquiv_of_homotopyEquiv hκ hμ (D := 0) (D' := 0) ⟨fun x => ?_, fun m x => ?_⟩
    ⟨fun x => ?_, fun m x => ?_⟩ n <;> simp

end Homotopy

section Descend

variable {k : Type*} [Field k] {H : Type*} [Group H]

theorem homologyEquiv_descend_of_homotopyEquiv (Λ : Subgroup H) {Ξ Θ : ℕ → Type*}
    [∀ n, MulAction H (Ξ n)] [∀ n, MulAction H (Θ n)]
    {d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)} {d' : ∀ n, (Θ (n + 1) →₀ k) →ₗ[k] (Θ n →₀ k)}
    {κ : ∀ n, (Ξ n →₀ k) →ₗ[k] (Θ n →₀ k)} {μ : ∀ n, (Θ n →₀ k) →ₗ[k] (Ξ n →₀ k)}
    {D : ∀ n, (Ξ n →₀ k) →ₗ[k] (Ξ (n + 1) →₀ k)} {D' : ∀ n, (Θ n →₀ k) →ₗ[k] (Θ (n + 1) →₀ k)}
    (hd : ∀ n, IsEquivariant (H := H) (d n)) (hd' : ∀ n, IsEquivariant (H := H) (d' n))
    (hκe : ∀ n, IsEquivariant (H := H) (κ n)) (hμe : ∀ n, IsEquivariant (H := H) (μ n))
    (hDe : ∀ n, IsEquivariant (H := H) (D n)) (hD'e : ∀ n, IsEquivariant (H := H) (D' n))
    (hκ : IsChainMap d d' κ) (hμ : IsChainMap d' d μ)
    (hD : IsChainHomotopy d d (fun n => (μ n).comp (κ n)) (fun _ => LinearMap.id) D)
    (hD' : IsChainHomotopy d' d' (fun n => (κ n).comp (μ n)) (fun _ => LinearMap.id) D')
    (n : ℕ) :
    Nonempty (homologyOf (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
        (fun n => descend Λ (d n)) n ≃ₗ[k]
      homologyOf (C := fun n => MulAction.orbitRel.Quotient Λ (Θ n) →₀ k)
        (fun n => descend Λ (d' n)) n) :=
  homologyEquiv_of_homotopyEquiv (isChainMap_descend Λ hd hd' hκe hκ)
    (isChainMap_descend Λ hd' hd hμe hμ) (isChainHomotopy_descend Λ hd hκe hμe hDe hD)
    (isChainHomotopy_descend Λ hd' hμe hκe hD'e hD') n

variable {P : Type*} [Preorder P] [MulAction H P] {Ξ Θ : ℕ → Type*} [∀ n, MulAction H (Ξ n)]
  [∀ n, MulAction H (Θ n)] {dΞ : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)}
  {dΘ : ∀ n, (Θ (n + 1) →₀ k) →ₗ[k] (Θ n →₀ k)} {sΞ : ∀ n, Ξ n → P} {sΘ : ∀ n, Θ n → P}

theorem homologyEquiv_descend_of_carriers (Λ : Subgroup H)
    (hmono : ∀ (h : H) {p q : P}, p ≤ q → h • p ≤ h • q)
    (hfreeΞ : ∀ n (h : H) (x : Ξ n), h • x = x → h = 1)
    (hfreeΘ : ∀ n (h : H) (x : Θ n), h • x = x → h = 1)
    (hdΞ : ∀ n, IsEquivariant (H := H) (dΞ n)) (hdΘ : ∀ n, IsEquivariant (H := H) (dΘ n))
    (hcΞ : IsComplex (C := fun n => Ξ n →₀ k) dΞ) (hcΘ : IsComplex (C := fun n => Θ n →₀ k) dΘ)
    (hεΞ : ∀ v, augmentation (Ξ 0) (dΞ 0 v) = 0) (hεΘ : ∀ v, augmentation (Θ 0) (dΘ 0 v) = 0)
    (hsΞ : IsAcyclicCarrier (H := H) dΞ sΞ) (hsΘ : IsAcyclicCarrier (H := H) dΘ sΘ) (n : ℕ) :
    Nonempty (homologyOf (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
        (fun n => descend Λ (dΞ n)) n ≃ₗ[k]
      homologyOf (C := fun n => MulAction.orbitRel.Quotient Λ (Θ n) →₀ k)
        (fun n => descend Λ (dΘ n)) n) := by
  obtain ⟨κ, hκe, hκc, hκ, hκε⟩ := exists_carried_chainMap hmono hfreeΞ hdΞ hdΘ hcΞ hεΞ hsΞ hsΘ
  obtain ⟨μ, hμe, hμc, hμ, hμε⟩ := exists_carried_chainMap hmono hfreeΘ hdΘ hdΞ hcΘ hεΘ hsΘ hsΞ
  obtain ⟨D, hDe, hD⟩ := exists_carried_homotopy hmono hfreeΞ hdΞ hdΞ hcΞ hsΞ hsΞ
    (F := fun n => (μ n).comp (κ n)) (G := fun _ => LinearMap.id)
    (fun n h v => by simp only [LinearMap.comp_apply, hκe n h v, hμe n h]) (fun _ _ _ => rfl)
    (fun n x => (hμc n).map_mem (hκc n x)) (fun _ x => single_mem_piece le_rfl 1)
    (fun n => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, hκ.apply, hμ.apply])
    (fun _ => rfl) (fun v => by simp only [LinearMap.comp_apply, hμε, hκε]) (fun _ => rfl)
  obtain ⟨D', hD'e, hD'⟩ := exists_carried_homotopy hmono hfreeΘ hdΘ hdΘ hcΘ hsΘ hsΘ
    (F := fun n => (κ n).comp (μ n)) (G := fun _ => LinearMap.id)
    (fun n h v => by simp only [LinearMap.comp_apply, hμe n h v, hκe n h]) (fun _ _ _ => rfl)
    (fun n x => (hκc n).map_mem (hμc n x)) (fun _ x => single_mem_piece le_rfl 1)
    (fun n => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, hκ.apply, hμ.apply])
    (fun _ => rfl) (fun v => by simp only [LinearMap.comp_apply, hμε, hκε]) (fun _ => rfl)
  exact homologyEquiv_descend_of_homotopyEquiv Λ hdΞ hdΘ hκe hμe hDe hD'e hκ hμ hD hD' n

end Descend

section Resolution

variable {k : Type} [Field k]

theorem fd_groupHomology_of {H : Type} [Group H] (A : Rep k H) (n : ℕ)
    (h : FiniteDimensional k (homologyOf (C := fun n => (Fin n → H) →₀ A)
      (fun n => (groupHomology.inhomogeneousChains.d A n).hom) n)) :
    FiniteDimensional k (groupHomology A n) := by
  have key : ∀ (j l : ℕ) (hj : (ComplexShape.down ℕ).prev n = j)
      (hl : (ComplexShape.down ℕ).next n = l),
      FiniteDimensional k
        ((LinearMap.ker ((groupHomology.inhomogeneousChains A).d n l).hom).map
          (LinearMap.range ((groupHomology.inhomogeneousChains A).d j n).hom).mkQ) →
      FiniteDimensional k (groupHomology A n) := by
    intro j l hj hl hfd
    have e1 := ((groupHomology.inhomogeneousChains A).homologyIsoSc' j n l hj hl).toLinearEquiv
    have e2 := ((groupHomology.inhomogeneousChains A).sc' j n l).moduleCatHomologyIso.toLinearEquiv
    have h3 := fd_quotient_codRestrict
      ((groupHomology.inhomogeneousChains A).sc' j n l).f.hom
      (LinearMap.ker ((groupHomology.inhomogeneousChains A).sc' j n l).g.hom)
      (fun _ => LinearMap.mem_ker.2
        (((groupHomology.inhomogeneousChains A).sc' j n l).moduleCat_zero_apply _)) hfd
    exact fd_of_nonempty' ⟨e1⟩ (fd_of_nonempty' ⟨e2⟩ h3)
  cases n with
  | zero =>
    refine key 1 0 (by simp) (by simp) ?_
    rw [(groupHomology.inhomogeneousChains A).shape 0 0 (by simp),
      groupHomology.inhomogeneousChains.d_def, ModuleCat.hom_zero, LinearMap.ker_zero]
    exact h
  | succ m =>
    refine key (m + 2) m (by simp) (by simp) ?_
    rw [groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def]
    exact h

variable {G : Type} [Group G] {Ξ : ℕ → Type} [∀ n, MulAction G (Ξ n)]

theorem homologyEquiv_descend_top (Λ : Subgroup G)
    {d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)}
    (hd : ∀ n, IsEquivariant (H := G) (d n)) (n : ℕ) :
    Nonempty (homologyOf (C := fun n => MulAction.orbitRel.Quotient (⊤ : Subgroup Λ) (Ξ n) →₀ k)
        (fun n => descend ⊤ (d n)) n ≃ₗ[k]
      homologyOf (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
        (fun n => descend Λ (d n)) n) := by
  let e : ∀ n, MulAction.orbitRel.Quotient (⊤ : Subgroup Λ) (Ξ n) ≃
      MulAction.orbitRel.Quotient Λ (Ξ n) := fun n =>
    Quotient.congr (Equiv.refl _) fun a b => by
      rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
        MulAction.mem_orbit_iff]
      exact ⟨fun ⟨g, hg⟩ => ⟨g.1, hg⟩, fun ⟨g, hg⟩ => ⟨⟨g, Subgroup.mem_top _⟩, hg⟩⟩
  have hproj : ∀ m (v : Ξ m →₀ k),
      Finsupp.domLCongr (R := k) (e m) (orbitProjection ⊤ v) = orbitProjection Λ v := by
    intro m v
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x c =>
      rw [orbitProjection_single, orbitProjection_single, Finsupp.domLCongr_single]
      rfl
  refine homologyEquiv_of_linearEquiv
    (C := fun n => MulAction.orbitRel.Quotient (⊤ : Subgroup Λ) (Ξ n) →₀ k)
    (C' := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
    (d := fun n => descend ⊤ (d n)) (d' := fun n => descend Λ (d n))
    (fun n => Finsupp.domLCongr (R := k) (e n))
    (fun m x => ?_) n
  obtain ⟨w, rfl⟩ := orbitProjection_surjective (⊤ : Subgroup Λ) x
  rw [descend_orbitProjection (⊤ : Subgroup Λ) (fun (h : Λ) v => hd m (h : G) v), hproj, hproj,
    descend_orbitProjection Λ (hd m)]

theorem fd_groupHomology_of_resolution {d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)}
    (hfree : ∀ n (g : G) (x : Ξ n), g • x = x → g = 1)
    (hd : ∀ n, IsEquivariant (H := G) (d n)) (hc : IsComplex (C := fun n => Ξ n →₀ k) d)
    (hε : ∀ v, augmentation (Ξ 0) (d 0 v) = 0) (hne : Nonempty (Ξ 0))
    (h0 : ∀ z, augmentation (Ξ 0) z = 0 → ∃ c, d 0 c = z)
    (hsucc : ∀ n z, d n z = 0 → ∃ c, d (n + 1) c = z) (Λ : Subgroup G) (n : ℕ)
    (h : FiniteDimensional k (homologyOf (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
        (fun n => descend Λ (d n)) n)) :
    FiniteDimensional k (groupHomology (Rep.trivial k Λ k) n) := by
  have hcar : IsAcyclicCarrier (H := Λ) (k := k) (P := Unit) d (fun _ _ => ()) :=
    ⟨fun _ _ _ => rfl, fun _ _ => mem_piece_unit _, fun _ => ⟨hne.some, le_rfl⟩,
      fun _ z _ hz => (h0 z hz).elim fun c hc => ⟨c, mem_piece_unit c, hc⟩,
      fun _ m z _ hz => (hsucc m z hz).elim fun c hc => ⟨c, mem_piece_unit c, hc⟩⟩
  refine fd_groupHomology_of _ n ?_
  have eI := homologyEquiv_of_linearEquiv (C := fun n => (Fin n → Λ) →₀ k)
    (C' := fun n => MulAction.orbitRel.Quotient (⊤ : Subgroup Λ) (barSet Λ n) →₀ k)
    (d := fun n => (groupHomology.inhomogeneousChains.d (Rep.trivial k Λ k) n).hom)
    (d' := fun n => descend ⊤ (orderedBoundary (k := k) (isFaceClosed_barSet Λ) n))
    (fun n => Finsupp.domLCongr (R := k) (barQuotientEquiv n))
    (fun m x => barQuotientEquiv_comm m x) n
  refine fd_of_nonempty' eI ?_
  refine fd_of_nonempty (homologyEquiv_descend_of_carriers (H := Λ) (k := k) (⊤ : Subgroup Λ)
    (fun _ {_ _} _ => le_rfl) (fun m g x hx => Subtype.ext (hfree m g x hx))
    (fun m g f hf => bar_free m g f hf) (fun m h v => hd m h v) isEquivariant_barBoundary hc
    (isComplex_orderedBoundary _) hε (augmentation_orderedBoundary_zero _) hcar
    isAcyclicCarrier_bar n) ?_
  exact fd_of_nonempty' (homologyEquiv_descend_top Λ hd n) h

end Resolution

section Main

open MulAction

theorem fd_groupHomology_semidirect (r : ℕ) (V : Type) [DecidableEq V]
    [MulAction (FreeGroup (Fin r)) V] (L : AbstractSimplicialComplex V)
    (hL : IsInvariant (FreeGroup (Fin r)) L)
    (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)
    (horb : Finite (orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite)
    (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.FiniteIndex]
    (Λ : Subgroup (SemidirectGroup hL Γ')) [Λ.FiniteIndex] (k : Type) [Field k] (q : ℕ) :
    FiniteDimensional k (groupHomology (Rep.trivial k Λ k) q) := by
  have : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) := ⟨hfree⟩
  obtain ⟨R₀, hR₀⟩ := exists_edgeLength_bound L hL hfree horb hloc
  have hfin : ∀ n, Finite (orbitRel.Quotient Λ ((cubeComplex r L R₀).cube n)) := fun n => by
    have := finite_cube_orbits R₀ hL Γ' horb hloc n
    have hN : Finite (orbitRel.Quotient Λ.normalCore ((cubeComplex r L R₀).cube n)) :=
      finite_orbitRel_subgroup _
    let f : orbitRel.Quotient Λ.normalCore ((cubeComplex r L R₀).cube n) →
        orbitRel.Quotient Λ ((cubeComplex r L R₀).cube n) :=
      Quotient.map id fun a b hab => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
        exact orbitRel_apply.2 (mem_orbit_iff.2 ⟨⟨g, Λ.normalCore_le g.2⟩, rfl⟩)
    refine Finite.of_surjective f fun o => ?_
    induction o using Quotient.inductionOn with
    | h y => exact ⟨Quotient.mk _ y, rfl⟩
  exact fd_groupHomology_of_resolution (Ξ := fun n => (cubeComplex r L R₀).cube n)
    (fun _ g x h => cube_free R₀ hL Γ' g x h) (isEquivariant_cubeBoundary R₀ k hL Γ')
    (isComplex_cubicalBoundary (k := k) (X := cubeComplex r L R₀))
    (fun v => augmentation_cubicalBoundary_zero v) ⟨baseCube R₀⟩
    (fun z hz => cube_exists_boundary_zero R₀ k hL hR₀ le_rfl z hz)
    (fun n z hz => cube_exists_boundary R₀ k hL hR₀ le_rfl n z hz) Λ q inferInstance

end Main

end

end P0037
