module

public import P0061.Theorems
public import B0175.Chains.Automorphism

@[expose] public section

namespace P0061

open B0080 B0175

theorem pow_apply_intertwine {F G : Type*} [Group F] [Group G] {ι : F →* G} {τ : MulAut F}
    {σ : MulAut G} (hσ : ∀ f, σ (ι f) = ι (τ f)) (m : ℕ) (f : F) :
    (σ ^ m) (ι f) = ι ((τ ^ m) f) := by
  induction m generalizing f with
  | zero => simp only [pow_zero, MulAut.one_apply]
  | succ m ih => rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, hσ, ih]

theorem comap_range_pow {F G : Type*} [Group F] [Group G] {ι : F →* G} {τ : MulAut F}
    {σ : MulAut G} (hσ : ∀ f, σ (ι f) = ι (τ f)) (m : ℕ) :
    ι.range.comap (MulEquiv.toMonoidHom (σ ^ m)) = ι.range := by
  ext x
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨((τ ^ m).symm f), (σ ^ m).injective ?_⟩
    rw [pow_apply_intertwine hσ, MulEquiv.apply_symm_apply, hf]
  · rintro ⟨f, rfl⟩
    exact ⟨(τ ^ m) f, (pow_apply_intertwine hσ m f).symm⟩

theorem remarked_chains {p : ℕ} {F G : Type*} [Group F] [Group G] {ι : F →* G}
    {τ : MulAut F} {σ : MulAut G} (hσ : ∀ f, σ (ι f) = ι (τ f))
    {c : ℕ → Subgroup F} {c' : ℕ → Subgroup G} (hc : IsResidualChain c)
    (hcp : ∀ j, ∃ e, (c j).index = p ^ e) (hc' : IsResidualChain c')
    (hc'p : ∀ j, ∃ e, (c' j).index = p ^ e) (hres : ∀ j, (c' j).comap ι = c j)
    (hsep : ⨅ j, (ι.range ⊔ c' j) = ι.range) (m : ℕ) :
    IsResidualChain (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ m))) ∧
      (∀ j, ∃ e, ((c j).comap (MulEquiv.toMonoidHom (τ ^ m))).index = p ^ e) ∧
      IsResidualChain (fun j => (c' j).comap (MulEquiv.toMonoidHom (σ ^ m))) ∧
      (∀ j, ∃ e, ((c' j).comap (MulEquiv.toMonoidHom (σ ^ m))).index = p ^ e) ∧
      (∀ j, ((c' j).comap (MulEquiv.toMonoidHom (σ ^ m))).comap ι =
        (c j).comap (MulEquiv.toMonoidHom (τ ^ m))) ∧
      ⨅ j, (ι.range ⊔ (c' j).comap (MulEquiv.toMonoidHom (σ ^ m))) = ι.range := by
  refine ⟨isResidualChain_comap_mulEquiv hc _, fun j => ?_, isResidualChain_comap_mulEquiv hc' _,
    fun j => ?_, fun j => ?_, ?_⟩
  · rw [index_comap_mulEquiv]
    exact hcp j
  · rw [index_comap_mulEquiv]
    exact hc'p j
  · ext f
    show (σ ^ m) (ι f) ∈ c' j ↔ (τ ^ m) f ∈ c j
    rw [pow_apply_intertwine hσ, ← hres j]
    exact Iff.rfl
  · have e : ∀ j, ι.range ⊔ (c' j).comap (MulEquiv.toMonoidHom (σ ^ m)) =
        (ι.range ⊔ c' j).comap (MulEquiv.toMonoidHom (σ ^ m)) := fun j => by
      rw [← Subgroup.comap_sup_eq (MulEquiv.toMonoidHom (σ ^ m)) _ _ (σ ^ m).surjective,
        comap_range_pow hσ]
    simp only [e]
    rw [← Subgroup.comap_iInf, hsep, comap_range_pow hσ]

theorem cor_remarking : ∀ p : ℕ, p.Prime → ∀ (F : Type) [Group F] (S : Finset F),
    Subgroup.closure (S : Set F) = ⊤ →
    ∃ (G : Type) (_ : Group G) (ι : F →* G), Group.FG G ∧ HasPropertyT G ∧
      Function.Injective ι ∧
      (∀ τ : MulAut F, (∀ s ∈ S, ∃ k, τ s = k * s * k⁻¹) →
        ∃ σ : MulAut G, ∀ f, σ (ι f) = ι (τ f)) ∧
      ∀ c : ℕ → Subgroup F, IsResidualChain c → (∀ j, ∃ e, (c j).index = p ^ e) →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
          (∀ j, (c' j).comap ι = c j) ∧ ⨅ j, (ι.range ⊔ c' j) = ι.range ∧
          ∀ (τ : MulAut F) (σ : MulAut G), (∀ f, σ (ι f) = ι (τ f)) → ∀ m : ℕ,
            IsResidualChain (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ m))) ∧
            (∀ j, ∃ e, ((c j).comap (MulEquiv.toMonoidHom (τ ^ m))).index = p ^ e) ∧
            IsResidualChain (fun j => (c' j).comap (MulEquiv.toMonoidHom (σ ^ m))) ∧
            (∀ j, ∃ e, ((c' j).comap (MulEquiv.toMonoidHom (σ ^ m))).index = p ^ e) ∧
            (∀ j, ((c' j).comap (MulEquiv.toMonoidHom (σ ^ m))).comap ι =
              (c j).comap (MulEquiv.toMonoidHom (τ ^ m))) ∧
            ⨅ j, (ι.range ⊔ (c' j).comap (MulEquiv.toMonoidHom (σ ^ m))) = ι.range := by
  intro p hp F _ S hS
  obtain ⟨G, _, ι, hFG, hT, hι, hext, hchain⟩ := thm_extension p hp F S hS
  refine ⟨G, inferInstance, ι, hFG, hT, hι, hext, fun c hc hcp => ?_⟩
  obtain ⟨c', hc', hc'p, hres, hsep⟩ := hchain c hc hcp
  exact ⟨c', hc', hc'p, hres, hsep, fun τ σ hσ m =>
    remarked_chains hσ hc hcp hc' hc'p hres hsep m⟩

end P0061
