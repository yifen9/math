module

public import B0190

@[expose] public section

namespace P0070

noncomputable section

open B0190 B0190.Statements B0190.Statements.Diagram

universe u v

variable {α : Type u} {P : Presentation α} {G : α → Type v} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a}

def cosetPerm (H : ∀ e : L.Edge, Subgroup (G (L.label e).1)) (e : L.Edge) :
    G (L.label e).1 →* Equiv.Perm (G (L.label e).1 ⧸ H e) :=
  MulAction.toPermHom _ _

def cosetAction (H : ∀ e : L.Edge, Subgroup (G (L.label e).1)) (x : α) :
    G x →* Equiv.Perm (Σ e : L.Edge, G (L.label e).1 ⧸ H e) where
  toFun k := Equiv.sigmaCongrRight fun e => localHom (cosetPerm H e) x k
  map_one' := by
    apply Equiv.ext
    rintro ⟨e, z⟩
    change Sigma.mk (β := fun e : L.Edge => G (L.label e).1 ⧸ H e) e
      (localHom (cosetPerm H e) x 1 z) = Sigma.mk e z
    simp only [map_one, Equiv.Perm.one_apply]
  map_mul' k l := by
    apply Equiv.ext
    rintro ⟨e, z⟩
    change Sigma.mk (β := fun e : L.Edge => G (L.label e).1 ⧸ H e) e
        (localHom (cosetPerm H e) x (k * l) z) =
      Sigma.mk e (localHom (cosetPerm H e) x k (localHom (cosetPerm H e) x l z))
    simp only [map_mul, Equiv.Perm.mul_apply]

theorem cosetAction_symm (H : ∀ e : L.Edge, Subgroup (G (L.label e).1)) (e : L.Edge) :
    (cosetAction H (L.label e).1 (L.label e).2).symm
        (Sigma.mk e (QuotientGroup.mk 1 : G (L.label e).1 ⧸ H e)) =
      Sigma.mk e (QuotientGroup.mk ((L.label e).2)⁻¹ : G (L.label e).1 ⧸ H e) := by
  apply (cosetAction H (L.label e).1 (L.label e).2).symm_apply_eq.mpr
  change Sigma.mk (β := fun e : L.Edge => G (L.label e).1 ⧸ H e) e (QuotientGroup.mk 1) =
    Sigma.mk e (localHom (cosetPerm H e) (L.label e).1 (L.label e).2
      (QuotientGroup.mk ((L.label e).2)⁻¹ : G (L.label e).1 ⧸ H e))
  rw [localHom_self]
  change Sigma.mk (β := fun e : L.Edge => G (L.label e).1 ⧸ H e) e (QuotientGroup.mk 1) =
    Sigma.mk e ((L.label e).2 • (QuotientGroup.mk ((L.label e).2)⁻¹ : G (L.label e).1 ⧸ H e))
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel]

theorem exists_coset_action (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (hl : ∀ r, (P.lhs r).length = (P.rhs r).length)
    (H : ∀ e : L.Edge, Subgroup (G (L.label e).1)) (hf : ∀ e, (H e).FiniteIndex)
    (hH : ∀ e, (L.label e).2 ∈ H e → (L.label e).2 = 1) :
    ∃ (X : Type v) (_ : Finite X) (f : DiagramGroup P G a →* Equiv.Perm X),
      Nat.card X = (∑ e, (H e).index) ^ a.length ∧ f (PresentedGroup.of L) ≠ 1 := by
  classical
  have : ∀ e, Finite (G (L.label e).1 ⧸ H e) := fun e => by
    have := hf e
    exact Subgroup.finite_quotient_of_finiteIndex
  have hw : Nonempty L.Edge := by
    by_contra he
    exact (pattern_separation hn h).1 fun z _ => (he ⟨z.2.1⟩).elim
  let : Inhabited (Σ e : L.Edge, G (L.label e).1 ⧸ H e) :=
    ⟨⟨Classical.choice hw, (QuotientGroup.mk 1 : G (L.label _).1 ⧸ H _)⟩⟩
  let c : (Σ e : L.Edge, G (L.label e).1 ⧸ H e) → L.EdgeColour :=
    fun z => (z.1, decide (z.2 ≠ (QuotientGroup.mk 1 : G (L.label z.1).1 ⧸ H z.1)))
  let x : L.Edge → Σ e : L.Edge, G (L.label e).1 ⧸ H e :=
    fun e => ⟨e, (QuotientGroup.mk 1 : G (L.label e).1 ⧸ H e)⟩
  have hx (e : L.Edge) : c (x e) = (e, false) := by simp [c, x]
  have hy (e : L.Edge) :
      let z := c ((cosetAction H (L.label e).1 (L.label e).2).symm (x e))
      z.1 = e ∧ (z.2 = false ↔ (L.label e).2 = 1) := by
    intro z
    have hz : z = c ⟨e, (QuotientGroup.mk ((L.label e).2)⁻¹ : G (L.label e).1 ⧸ H e)⟩ :=
      congrArg c (cosetAction_symm H e)
    have hk : (QuotientGroup.mk ((L.label e).2)⁻¹ : G (L.label e).1 ⧸ H e) =
        QuotientGroup.mk 1 ↔ (L.label e).2 = 1 := by
      rw [QuotientGroup.eq, inv_inv, mul_one]
      exact ⟨hH e, fun h1 => h1 ▸ (H e).one_mem⟩
    rw [hz]
    refine ⟨rfl, ?_⟩
    change decide ((QuotientGroup.mk ((L.label e).2)⁻¹ : G (L.label e).1 ⧸ H e) ≠
      QuotientGroup.mk 1) = false ↔ _
    rw [decide_eq_false_iff_not, not_not]
    exact hk
  obtain ⟨_, _, hc, he⟩ := coloured_of_edgeMap c x (cosetAction H) hx hy
  obtain ⟨M, _, hM⟩ := hc.exists_action hn h hl (cosetAction H) he
  refine ⟨Fin a.length → Σ e : L.Edge, G (L.label e).1 ⧸ H e, inferInstance,
    M.diagramAction a, ?_, hM⟩
  let : ∀ e, Fintype (G (L.label e).1 ⧸ H e) := fun _ => Fintype.ofFinite _
  change Nat.card (Fin a.length → Σ e : L.Edge, G (L.label e).1 ⧸ H e) =
    (∑ e, Nat.card (G (L.label e).1 ⧸ H e)) ^ a.length
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma]

end

end P0070
