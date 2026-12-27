module

public import P0037.Transfer

@[expose] public section

namespace P0037

noncomputable section

open B0096 Lueck Filter Topology Pointwise

theorem cor_residually_p_all {W : Type*} (Gr : SimpleGraph W) (p : ℕ) [Fact p.Prime]
    {a : RightAngledArtinGroup Gr} (ha : a ≠ 1) :
    ∃ H : Subgroup (RightAngledArtinGroup Gr), H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧
      a ∉ H := by
  classical
  obtain ⟨U, hU⟩ := RightAngledArtinGroup.exists_finset_mem_range a
  obtain ⟨a', rfl⟩ := MonoidHom.mem_range.1 hU
  have : Fintype ((U : Set W)) := (U.finite_toSet).fintype
  have ha' : a' ≠ 1 := by
    rintro rfl
    exact ha (map_one _)
  obtain ⟨H', hn, ⟨e, he⟩, hnot⟩ :=
    exists_normal_pPower_not_mem (Gr := Gr.induce (U : Set W)) (p := p) ha'
  have hsurj : Function.Surjective (RightAngledArtinGroup.retraction (Gr := Gr) (U : Set W)) :=
    fun x => ⟨_, RightAngledArtinGroup.retraction_inclusion _ x⟩
  refine ⟨H'.comap (RightAngledArtinGroup.retraction (U : Set W)), hn.comap _, ⟨e, ?_⟩, ?_⟩
  · rw [Subgroup.index_comap_of_surjective _ hsurj, he]
  · rw [Subgroup.mem_comap, RightAngledArtinGroup.retraction_inclusion]
    exact hnot

theorem cor_transfer_all (p : ℕ) [Fact p.Prime] (r a b : ℕ) (hb : 1 ≤ b)
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r)))) :
    ∃ (V : Type) (_ : DecidableEq V) (_ : MulAction (FreeGroup (Fin r)) V)
      (L : AbstractSimplicialComplex V) (hL : IsInvariant (FreeGroup (Fin r)) L) (χ : ℤ)
      (S : Finset (FreeGroup (Fin r))), 1 ∉ S ∧
      ∀ (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.Normal] [Γ'.FiniteIndex], (∀ s ∈ S, s ∉ Γ') →
        (∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧ X.IsConnected ∧
          (0 < r → X.HasDimension 5) ∧
          Nonempty (SemidirectGroup hL Γ' ≃* X.FundamentalGroup v)) ∧
        ∀ (Ξ : ℕ → Subgroup (FreeGroup (Fin r))) (_ : ∀ j, (Ξ j).Normal), IsResidualChain Ξ →
          (∀ j, Ξ j ≤ Γ') →
          ∃ Y : ℕ → Subgroup (SemidirectGroup hL Γ'), IsResidualChain Y ∧
            (∀ j, (Y j).comap SemidirectProduct.inr = (Ξ j).subgroupOf Γ') ∧
            Tendsto (fun j => (groupBetti (ZMod p) (Y j) 4 : ℝ) / (Y j).index -
              Γ'.index * normalizedNullity M (Ξ j)) atTop (𝓝 0) ∧
            Tendsto (fun j => (groupBetti (ZMod p) (Y j) 3 : ℝ) / (Y j).index -
              Γ'.index * (normalizedNullity M (Ξ j) + χ)) atTop (𝓝 0) := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  obtain ⟨V, _, _, L, hL, hfree, horb, hloc, hdim, χ, hβ⟩ := exists_realisation (p := p) M
  obtain ⟨S, hS1, hS⟩ := specialRealisation r V L hL hfree horb hloc
  refine ⟨V, inferInstance, inferInstance, L, hL, χ, S, hS1, fun Γ' _ _ hΓ' => ?_⟩
  obtain ⟨⟨X, v, -, hcpt, hconn, hdimX, he, hspec⟩, hlift, -, hformula⟩ := hS Γ'
  refine ⟨⟨X, v, hspec hΓ', hcpt, hconn, fun hr => hdimX hr 3 hdim, he⟩,
    fun Ξ _ hΞ hle => ?_⟩
  obtain ⟨Y, hY, hcomap⟩ := hlift Ξ hΞ hle
  exact ⟨Y, hY, hcomap,
    tendsto_sub_of_lift M hL χ hβ Γ' hformula Y Ξ hΞ.1 hY hΞ hle hcomap⟩

section Counting

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (hL : IsInvariant (FreeGroup (Fin r)) L)

theorem index_ker_chainHom_eq (Λ : Subgroup (FreeGroup (Fin r))) [Λ.Normal]
    (N : Subgroup (RightAngledArtinGroup (quotientGraph hL Λ))) [N.Normal]
    (hN : ∀ (γ : FreeGroup (Fin r)) (a : RightAngledArtinGroup (quotientGraph hL Λ)), a ∈ N →
      quotientAut hL Λ γ a ∈ N)
    (Γ' : Subgroup (FreeGroup (Fin r))) :
    (chainHom hL Λ N hN Γ').ker.index = N.index * Λ.relIndex Γ' := by
  rw [Subgroup.index_ker, Subgroup.index_eq_card N, ← Lueck.card_map_mk' Λ Γ', ← Nat.card_prod]
  let f : (chainHom hL Λ N hN Γ').range →
      (RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) × (Γ'.map (QuotientGroup.mk' Λ)) :=
    fun x => (x.1.left, ⟨x.1.right, by
      obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 x.2
      refine Subgroup.mem_map.2 ⟨g.right, g.right.2, ?_⟩
      rw [← hg, chainHom_right]
      rfl⟩)
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun x y h => ?_, fun z => ?_⟩)
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun z => (z.2 : FreeGroup (Fin r) ⧸ Λ)) h
    exact Subtype.ext (SemidirectProduct.ext h1 h2)
  · obtain ⟨u, w, hw⟩ := z
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hw
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨a, rfl⟩ := quotientGraphMap_surjective hL Λ a'
    let g : SemidirectGroup hL Γ' := ⟨a, ⟨γ, hγ⟩⟩
    exact ⟨⟨chainHom hL Λ N hN Γ' g, g, rfl⟩, Prod.ext rfl (Subtype.ext rfl)⟩

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

theorem card_vertex_orbits_mul_index_eq {Γ' : Subgroup (FreeGroup (Fin r))}
    (Λ : Subgroup (SemidirectGroup hL Γ')) [hΛ : Λ.Normal] :
    Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) *
      (Λ.comap SemidirectProduct.inr).index = Λ.index := by
  let H : Subgroup (SemidirectGroup hL Γ') :=
    (SemidirectProduct.inr : Γ' →* SemidirectGroup hL Γ').range
  let x₀ : (𝒴).cube 0 := vertexCube (subdivisionGraph L) (subdivisionGraph_adj_iff L) 1
  have hext : ∀ y y' : (𝒴).cube 0, y.1.1 = y'.1.1 → y = y' := fun y y' h =>
    Subtype.ext (Prod.ext h (funext fun i => i.elim0))
  have hv : ∀ g : SemidirectGroup hL Γ', (g • x₀).1.1 = g.left := fun g => by
    change g.left * artinAction L hL g.right 1 = g.left
    rw [map_one, mul_one]
  have stab : ∀ g : SemidirectGroup hL Γ', g • x₀ = x₀ ↔ g ∈ H := by
    intro g
    constructor
    · intro h
      have h1 : g.left = 1 := (hv g).symm.trans ((congrArg (fun y => y.1.1) h).trans rfl)
      exact ⟨g.right, SemidirectProduct.ext (by rw [SemidirectProduct.left_inr, h1]) rfl⟩
    · rintro ⟨γ, rfl⟩
      exact hext _ _ ((hv _).trans rfl)
  have key : ∀ g g' : SemidirectGroup hL Γ',
      Quotient.mk (MulAction.orbitRel Λ ((𝒴).cube 0)) (g • x₀) = Quotient.mk _ (g' • x₀) ↔
        g⁻¹ * g' ∈ H ⊔ Λ := by
    intro g g'
    constructor
    · intro hq
      obtain ⟨l, hl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hq))
      have hl' : (l : SemidirectGroup hL Γ') • (g' • x₀) = g • x₀ := hl
      have h1 : (g⁻¹ * (l : SemidirectGroup hL Γ') * g') • x₀ = x₀ := by
        rw [mul_smul, mul_smul, hl', inv_smul_smul]
      have h2 := (stab _).1 h1
      have h3 := hΛ.conj_mem _ (inv_mem l.2) g⁻¹
      rw [inv_inv] at h3
      have e : g⁻¹ * g' = (g⁻¹ * (l : SemidirectGroup hL Γ')⁻¹ * g) *
          (g⁻¹ * (l : SemidirectGroup hL Γ') * g') := by group
      rw [e]
      exact mul_mem (Subgroup.mem_sup_right h3) (Subgroup.mem_sup_left h2)
    · intro h
      have h' : g⁻¹ * g' ∈
          ((H : Set (SemidirectGroup hL Γ')) * (Λ : Set (SemidirectGroup hL Γ'))) := by
        rw [← Subgroup.mul_normal]
        exact h
      obtain ⟨w, hw, u, hu, huw⟩ := Set.mem_mul.1 h'
      refine Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
        ⟨⟨g * w * u⁻¹ * w⁻¹ * g⁻¹, ?_⟩, ?_⟩))
      · have := hΛ.conj_mem _ (inv_mem hu) (g * w)
        rw [mul_inv_rev] at this
        simpa only [mul_assoc] using this
      · have hg' : g' = g * (w * u) := by rw [huw, mul_inv_cancel_left]
        change (g * w * u⁻¹ * w⁻¹ * g⁻¹) • (g' • x₀) = g • x₀
        rw [← mul_smul, hg', show g * w * u⁻¹ * w⁻¹ * g⁻¹ * (g * (w * u)) = g * w by group,
          mul_smul, (stab w).2 hw]
  have hcard : Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) = (H ⊔ Λ).index := by
    rw [Subgroup.index_eq_card]
    let F : SemidirectGroup hL Γ' ⧸ (H ⊔ Λ) → MulAction.orbitRel.Quotient Λ ((𝒴).cube 0) :=
      Quotient.lift (fun g => Quotient.mk (MulAction.orbitRel Λ ((𝒴).cube 0)) (g • x₀))
        fun g g' h => (key g g').2 (QuotientGroup.leftRel_apply.1 h)
    refine (Nat.card_congr (Equiv.ofBijective F ⟨fun a b h => ?_, fun o => ?_⟩)).symm
    · induction a using QuotientGroup.induction_on
      induction b using QuotientGroup.induction_on
      exact QuotientGroup.eq.2 ((key _ _).1 h)
    · induction o using Quotient.inductionOn with
      | h y =>
      refine ⟨((SemidirectProduct.inl y.1.1 : SemidirectGroup hL Γ') :
        SemidirectGroup hL Γ' ⧸ (H ⊔ Λ)), ?_⟩
      change Quotient.mk _ ((SemidirectProduct.inl y.1.1 : SemidirectGroup hL Γ') • x₀) =
        Quotient.mk _ y
      rw [hext _ y ((hv _).trans rfl)]
  rw [hcard, Subgroup.index_comap, ← Subgroup.relIndex_sup_right, mul_comm]
  exact Subgroup.relIndex_mul_index le_sup_right

end Counting

end

end P0037
