module

public import P0070.Theorems

@[expose] public section

namespace P0070

noncomputable section

open B0190 B0190.Statements
open B0062.Statements (IsSofic IsLinearSofic)

universe u v w

theorem locallyEmbeddable_of_residuallyFinite {H : Type*} [Group H]
    (h : Group.ResiduallyFinite H) : IsLocallyEmbeddableInFiniteGroups H := by
  classical
  apply locallyEmbeddable_of_separating
  intro F x hx
  obtain ⟨U, hU⟩ := exists_separating_quotient h x
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (H ⧸ U.toSubgroup)
  let f : H →* H ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
  let σ : H → Equiv.Perm (Fin m) := fun y => e.permCongr (Equiv.mulLeft (f y))
  have hm (y z : H) : σ (y * z) = σ y * σ z := by
    unfold σ
    rw [← Equiv.permCongr_mul, map_mul]
    congr 1
    exact Equiv.ext fun t => mul_assoc (f y) (f z) t
  have h1 : σ 1 = 1 :=
    mul_left_cancel (show σ 1 * σ 1 = σ 1 * 1 by rw [← hm, one_mul, mul_one])
  refine ⟨Equiv.Perm (Fin m), inferInstance, inferInstance, σ, ⟨h1, fun y _ z _ => hm y z⟩, ?_⟩
  intro he
  have h2 : e (f x * e.symm (e 1)) = e 1 :=
    congrArg (fun p : Equiv.Perm (Fin m) => p (e 1)) he
  rw [Equiv.symm_apply_apply, mul_one] at h2
  exact hx (hU.mp (e.injective h2))

theorem locallyEmbeddable_of_subsingleton {H : Type*} [Group H] [Subsingleton H] :
    IsLocallyEmbeddableInFiniteGroups H :=
  fun _ => ⟨Unit, inferInstance, inferInstance, fun _ => 1, rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => Subsingleton.elim _ _⟩

theorem cor_baseChange (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a b : List α) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hr : ReachableWord P g a b) :
    (IsSofic (pictureProduct P G g a) ↔ IsSofic (pictureProduct P G g b)) ∧
    (∀ (k : Type w) [Field k],
      IsLinearSofic k (pictureProduct P G g a) ↔ IsLinearSofic k (pictureProduct P G g b)) ∧
    (Group.ResiduallyFinite (pictureProduct P G g a) ↔
      Group.ResiduallyFinite (pictureProduct P G g b)) ∧
    (IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a) ↔
      IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g b)) := by
  obtain ⟨-, e, -, -⟩ := ((thm_criterion.{u, v, 0}).1 α P G g a hn).2.2.2.2.2.2 b hr
  exact ⟨⟨isSofic_of_injective e.toMonoidHom e.injective,
      isSofic_of_injective e.symm.toMonoidHom e.symm.injective⟩,
    fun _ _ => ⟨isLinearSofic_of_injective e.toMonoidHom e.injective,
      isLinearSofic_of_injective e.symm.toMonoidHom e.symm.injective⟩,
    ⟨residuallyFinite_of_injective e.toMonoidHom e.injective,
      residuallyFinite_of_injective e.symm.toMonoidHom e.symm.injective⟩,
    ⟨locallyEmbeddable_of_injective e.toMonoidHom e.injective,
      locallyEmbeddable_of_injective e.symm.toMonoidHom e.symm.injective⟩⟩

theorem cor_mixed (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a : List α) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : ∀ c x, ReachableWord P g a c → x ∈ c →
      Group.ResiduallyFinite (G x) ∨ IsLocallyEmbeddableInFiniteGroups (G x)) :
    IsSofic (pictureProduct P G g a) ∧
    (∀ (k : Type w) [Field k], IsLinearSofic k (pictureProduct P G g a)) ∧
    ((∀ r, (P.lhs r).length = (P.rhs r).length) →
      IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a)) := by
  obtain ⟨hs, -, hl, -⟩ := (thm_criterion.{u, v, w}).1 α P G g a hn
  have hS : IsSofic (pictureProduct P G g a) := hs.mpr fun c x hc hx =>
    (h c x hc hx).elim isSofic_of_residuallyFinite sofic_of_locallyEmbeddable
  refine ⟨hS, hl hS, fun hlen => ?_⟩
  exact ((thm_finite.{u, v, 0} α P G g a hn).2.2 hlen).2.2.1.mpr fun c x hc hx =>
    (h c x hc hx).elim locallyEmbeddable_of_residuallyFinite id

theorem cor_subsingleton (α : Type u) (P : Presentation α) (G : α → Type v)
    [∀ x, Group (G x)] (g : Geometry) (a : List α) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : ∀ c x, ReachableWord P g a c → x ∈ c → Subsingleton (G x)) :
    IsSofic (pictureProduct P G g a) ∧
    (∀ (k : Type w) [Field k], IsLinearSofic k (pictureProduct P G g a)) ∧
    ((∀ r, (P.lhs r).length = (P.rhs r).length) →
      IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a)) :=
  cor_mixed α P G g a hn fun c x hc hx =>
    Or.inr (haveI := h c x hc hx; locallyEmbeddable_of_subsingleton)

theorem cor_unit (α : Type u) (P : Presentation α) (g : Geometry) (a : List α)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (hl : ∀ r, (P.lhs r).length = (P.rhs r).length) :
    Group.ResiduallyFinite (pictureProduct P (fun _ => Unit) g a) ∧
    IsLocallyEmbeddableInFiniteGroups (pictureProduct P (fun _ => Unit) g a) ∧
    ∀ F : Finset (pictureProduct P (fun _ => Unit) g a),
      ∃ (H : Type u) (_ : Group H) (_ : Finite H)
        (f : DiagramGroup P (fun _ => Unit) a →* H),
        Set.InjOn (fun x : pictureProduct P (fun _ => Unit) g a => f x.val) F := by
  obtain ⟨-, -, h⟩ := thm_finite.{u, 0, 0} α P (fun _ => Unit) g a hn
  obtain ⟨hr, hf, he, -⟩ := h hl
  have hR := hr.mpr fun _ _ _ _ => inferInstance
  exact ⟨hR, he.mpr fun _ _ _ _ => locallyEmbeddable_of_subsingleton, hf hR⟩

theorem cor_finiteImages (α : Type u) (P : Presentation α) (G : α → Type v)
    [∀ x, Group (G x)] (g : Geometry) (a : List α) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hl : ∀ r, (P.lhs r).length = (P.rhs r).length) :
    Group.ResiduallyFinite (pictureProduct P G g a) ↔
      ∀ F : Finset (pictureProduct P G g a),
        ∃ (H : Type (max u v)) (_ : Group H) (_ : Finite H) (f : DiagramGroup P G a →* H),
          Set.InjOn (fun x : pictureProduct P G g a => f x.val) F := by
  classical
  refine ⟨((thm_finite.{u, v, 0} α P G g a hn).2.2 hl).2.1, fun h => ?_⟩
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  obtain ⟨H, hH, hfin, f, hf⟩ := h {1, x}
  refine ⟨H, hH, hfin, f.comp (pictureProduct P G g a).subtype, fun he => hx ?_⟩
  exact hf (by simp) (by simp) (by simpa using he)

theorem cor_loopFamily (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a : List α) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hl : ∀ r, (P.lhs r).length = (P.rhs r).length)
    (hr : ∀ c x, ReachableWord P g a c → x ∈ c → Group.ResiduallyFinite (G x))
    (m : ℕ) (L : Fin m → Diagram P G a a) (hL : ∀ i, IsReducedLoop g (L i)) :
    ∃ (U : ∀ i, ∀ s : (L i).Edge, FiniteIndexNormalSubgroup (G ((L i).label s).1))
      (X : Type v) (_ : Finite X) (f : DiagramGroup P G a →* Equiv.Perm X),
      (∀ i s, QuotientGroup.mk' (U i s).toSubgroup ((L i).label s).2 = 1 ↔
        ((L i).label s).2 = 1) ∧
      Nat.card X =
        ∑ i, (∑ s, Nat.card (G ((L i).label s).1 ⧸ (U i s).toSubgroup)) ^ a.length ∧
      ∀ i, f (PresentedGroup.of (L i)) ≠ 1 := by
  have hD := (thm_finite.{u, v, 0} α P G g a hn).2.2 hl
  have hR := hD.1.mpr hr
  choose U X hX f hU hc hf using fun i => hD.2.2.2 hR (L i) (hL i)
  refine ⟨U, Σ i, X i, inferInstance,
    (Equiv.Perm.sigmaCongrRightHom X).comp (MonoidHom.pi f), hU, ?_, fun i he => hf i ?_⟩
  · rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun i _ => hc i
  · rw [MonoidHom.comp_apply] at he
    have h1 := Equiv.Perm.sigmaCongrRightHom_injective (he.trans (map_one _).symm)
    exact congrFun h1 i

theorem cor_separation (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a : List α) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (k : Type w) [Field k]
    (h : ∀ c x, ReachableWord P g a c → x ∈ c → IsLinearSofic k (G x)) :
    HasUniformSeparation k (pictureProduct P G g a) :=
  (thm_criterion.{0, max u v, w}).2 k _
    ((((thm_criterion.{u, v, w}).1 α P G g a hn).2.1 k).mpr h)

theorem mem_of_rearranges {α : Type u} {g : Geometry} {c c' : List α}
    (h : g.Rearranges c c') {x : α} (hx : x ∈ c') : x ∈ c := by
  cases g with
  | braided => exact (show c.Perm c' from h).mem_iff.mpr hx
  | annular =>
    obtain ⟨k, rfl⟩ := h
    exact List.mem_rotate.mp hx
  | planar => exact (show c' = c from h) ▸ hx

theorem mem_of_reachable_of_isEmpty {α : Type u} {P : Presentation α} [IsEmpty P.Name]
    {g : Geometry} {a c : List α} (h : ReachableWord P g a c) : ∀ x ∈ c, x ∈ a := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ _ r => exact isEmptyElim r.1
  | rearrange _ hr ih => exact fun x hx => ih x (mem_of_rearranges hr hx)

theorem reachable_letters_iff_of_isEmpty {α : Type u} (P : Presentation α) [IsEmpty P.Name]
    (g : Geometry) (a : List α) (p : α → Prop) :
    (∀ c x, ReachableWord P g a c → x ∈ c → p x) ↔ ∀ x ∈ a, p x :=
  ⟨fun h x hx => h a x (.refl a) hx,
    fun h _ x hc hx => h x (mem_of_reachable_of_isEmpty hc x hx)⟩

theorem cor_noNames (α : Type u) (P : Presentation α) [IsEmpty P.Name] (G : α → Type v)
    [∀ x, Group (G x)] (g : Geometry) (a : List α) :
    (IsSofic (pictureProduct P G g a) ↔ ∀ x ∈ a, IsSofic (G x)) ∧
    (∀ (k : Type w) [Field k], IsLinearSofic k (pictureProduct P G g a) ↔
      ∀ x ∈ a, IsLinearSofic k (G x)) ∧
    (Group.ResiduallyFinite (pictureProduct P G g a) ↔
      ∀ x ∈ a, Group.ResiduallyFinite (G x)) ∧
    (IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a) ↔
      ∀ x ∈ a, IsLocallyEmbeddableInFiniteGroups (G x)) := by
  have hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [] := fun r => isEmptyElim r
  have hl : ∀ r, (P.lhs r).length = (P.rhs r).length := fun r => isEmptyElim r
  obtain ⟨hs, hk, -⟩ := (thm_criterion.{u, v, w}).1 α P G g a hn
  obtain ⟨hr, -, he, -⟩ := (thm_finite.{u, v, 0} α P G g a hn).2.2 hl
  exact ⟨hs.trans (reachable_letters_iff_of_isEmpty P g a _),
    fun k _ => (hk k).trans (reachable_letters_iff_of_isEmpty P g a _),
    hr.trans (reachable_letters_iff_of_isEmpty P g a _),
    he.trans (reachable_letters_iff_of_isEmpty P g a _)⟩

end

end P0070
