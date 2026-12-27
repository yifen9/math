module

public import B0096

@[expose] public section

namespace P0037

noncomputable section

open B0096 Filter Topology Pointwise

theorem groupBetti_eq_of_mulEquiv {k : Type} [Field k] {G G' : Type} [Group G] [Group G']
    (H : Subgroup G) (H' : Subgroup G') (e : H ≃* H') (q : ℕ) :
    groupBetti k H q = groupBetti k H' q := by
  unfold groupBetti
  exact LinearEquiv.finrank_eq (groupHomology.mapIso (A := Rep.trivial k H k)
    (B := Rep.trivial k H' k) e (LinearEquiv.refl k k)
    (fun _ => LinearMap.ext fun _ => rfl) q).toLinearEquiv

theorem subsingleton_freeGroup_zero : Subsingleton (FreeGroup (Fin 0)) := by
  have h : ∀ g : FreeGroup (Fin 0), g = 1 := fun g =>
    FreeGroup.induction_on g rfl (fun x => x.elim0) (fun x _ => x.elim0)
      fun x y hx hy => by rw [hx, hy, one_mul]
  exact ⟨fun a b => (h a).trans (h b).symm⟩

@[instance_reducible] def trivialAction (V : Type) : MulAction (FreeGroup (Fin 0)) V where
  smul _ v := v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialAction

abbrev orderedBetti {V : Type} [DecidableEq V] (k : Type) [Field k]
    (L : AbstractSimplicialComplex V) (n : ℕ) : ℕ :=
  quotientBetti k L (⊥ : Subgroup (FreeGroup (Fin 0))) n

theorem cor_raag_growth (V : Type) [DecidableEq V] [Fintype V] (L : AbstractSimplicialComplex V)
    (k : Type) [Field k] (q : ℕ) (hq : 3 ≤ q)
    (c : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph L))) (hc : IsResidualChain c) :
    Tendsto (fun j => (groupBetti k (c j) q : ℝ) / (c j).index) atTop
      (𝓝 (orderedBetti k L (q - 1))) := by
  have := subsingleton_freeGroup_zero
  have hL : IsInvariant (FreeGroup (Fin 0)) L := by
    intro g s hs
    have hgs : g • s = s := by
      ext v
      rw [Finset.mem_smul_finset]
      exact ⟨fun ⟨x, hx, h⟩ => by rw [← h]; exact hx, fun h => ⟨v, h, rfl⟩⟩
    rw [hgs]
    exact hs
  have hfree : ∀ (g : FreeGroup (Fin 0)) (v : V), g • v = v → g = 1 :=
    fun g _ _ => Subsingleton.elim g 1
  have horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin 0)) V) := Quotient.finite _
  have hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite := fun _ => Set.toFinite _
  obtain ⟨_, -, hS⟩ := specialRealisation 0 V L hL hfree horb hloc
  obtain ⟨-, -, -, hformula⟩ := hS ⊤
  have : Subsingleton (⊤ : Subgroup (FreeGroup (Fin 0))) :=
    ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  let e : RightAngledArtinGroup (subdivisionGraph L) ≃* SemidirectGroup hL ⊤ :=
    MulEquiv.ofBijective
      (SemidirectProduct.inl : RightAngledArtinGroup (subdivisionGraph L) →* SemidirectGroup hL ⊤)
      ⟨SemidirectProduct.inl_injective, fun x =>
      ⟨x.left, SemidirectProduct.ext rfl (Subsingleton.elim _ _)⟩⟩
  have hY : IsResidualChain fun j => (c j).map e.toMonoidHom :=
    ⟨fun j => (hc.1 j).map e.toMonoidHom e.surjective,
      fun j => ⟨(Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective
        (c j)).trans_ne (hc.2.1 j).index_ne_zero⟩,
      fun _ _ h => Subgroup.map_mono (hc.2.2.1 h),
      (Subgroup.map_iInf e.toMonoidHom e.injective c).symm.trans
        (by rw [hc.2.2.2, Subgroup.map_bot])⟩
  have hbetti : ∀ j, groupBetti k ((c j).map e.toMonoidHom) q = groupBetti k (c j) q :=
    fun j => (groupBetti_eq_of_mulEquiv _ _
      (Subgroup.equivMapOfInjective (c j) e.toMonoidHom e.injective) q).symm
  have hindex : ∀ j, ((c j).map e.toMonoidHom).index = (c j).index :=
    fun j => Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective (c j)
  have hsub : ∀ j, (((c j).map e.toMonoidHom).comap SemidirectProduct.inr).map
      (⊤ : Subgroup (FreeGroup (Fin 0))).subtype = ⊥ := fun _ => Subgroup.ext fun x => by
    rw [Subsingleton.elim x 1]
    exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩
  have hidx : ∀ j, (((c j).map e.toMonoidHom).comap SemidirectProduct.inr).index = 1 :=
    fun _ => Subgroup.index_eq_one.2 (Subgroup.ext fun x => by
      rw [Subsingleton.elim x 1]
      exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩)
  have h' : Tendsto (fun j => (groupBetti k (c j) q : ℝ) / (c j).index -
      orderedBetti k L (q - 1)) atTop (𝓝 0) := by
    refine (hformula _ hY k q hq).congr fun j => ?_
    rw [hbetti, hindex, hsub, hidx, Nat.cast_one, div_one]
  have := h'.add_const (orderedBetti k L (q - 1) : ℝ)
  rw [zero_add] at this
  exact this.congr fun j => sub_add_cancel _ _

end

end P0037
