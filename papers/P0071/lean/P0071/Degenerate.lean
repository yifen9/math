module

public import P0071.Theorems

public section

namespace P0071

open B0192 MulAction

universe u

theorem thm_tree_combination_single_vertex (G : Type u) [Group G] (T : TreeAction G)
    [Subsingleton T.V] (v : T.V) :
    stabilizer G v = ⊤ ∧
      (IsHughesFreeEmbeddable (stabilizer G v) → IsHughesFreeEmbeddable G) ∧
      (IsHereditarilyHughesFreeEmbeddable (stabilizer G v) →
        IsHereditarilyHughesFreeEmbeddable G) := by
  have hst : stabilizer G v = ⊤ :=
    eq_top_iff.2 fun _ _ => mem_stabilizer_iff.2 (Subsingleton.elim _ _)
  refine ⟨hst, fun h => ?_, fun h => ?_⟩
  · exact isHughesFreeEmbeddable_of_mulEquiv
      ((MulEquiv.subgroupCongr hst).trans Subgroup.topEquiv) h
  · exact isHereditarilyHughesFreeEmbeddable_of_cofinal fun _ _ =>
      ⟨stabilizer G v, by rw [hst]; exact le_top, h⟩

theorem thm_locally_cyclic_edges_single_vertex (G : Type u) [Group G] (T : TreeAction G)
    [Subsingleton T.V] (v : T.V) :
    (∀ a b : T.V, ¬ T.graph.Adj a b) ∧
      (IsLocallyIndicable (stabilizer G v) → IsLocallyIndicable G) ∧
      (IsLewin (stabilizer G v) → IsLewin G) := by
  have hst : stabilizer G v = ⊤ :=
    eq_top_iff.2 fun _ _ => mem_stabilizer_iff.2 (Subsingleton.elim _ _)
  refine ⟨fun a b h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain rfl := Subsingleton.elim a b
    exact h.ne rfl
  · exact isLocallyIndicable_of_injective
      ((MulEquiv.subgroupCongr hst).trans Subgroup.topEquiv).symm.toMonoidHom
      ((MulEquiv.subgroupCongr hst).trans Subgroup.topEquiv).symm.injective h
  · refine isLewin_of_locallyElliptic T (fun w => ?_) fun _ _ =>
      ⟨v, by rw [hst]; exact le_top⟩
    obtain rfl := Subsingleton.elim w v
    exact h

theorem thm_one_relator_products_trivial_factor :
    (∀ (A B : Type u) [Group A] [Group B] [Subsingleton A] (w : Monoid.Coprod A B),
      ∃ b : B, IsConj w (Monoid.Coprod.inr b)) ∧
    ∀ (A B : Type u) [Group A] [Group B] [Subsingleton B] (w : Monoid.Coprod A B),
      ∃ a : A, IsConj w (Monoid.Coprod.inl a) := by
  refine ⟨fun A B _ _ _ w => ?_, fun A B _ _ _ w => ?_⟩
  · have h : ∃ b : B, w = Monoid.Coprod.inr b := by
      induction w using Monoid.Coprod.induction_on with
      | inl a => exact ⟨1, by rw [Subsingleton.elim a 1, map_one, map_one]⟩
      | inr b => exact ⟨b, rfl⟩
      | mul x y hx hy =>
        obtain ⟨b, rfl⟩ := hx
        obtain ⟨c, rfl⟩ := hy
        exact ⟨b * c, (map_mul _ _ _).symm⟩
    obtain ⟨b, hb⟩ := h
    exact ⟨b, hb ▸ IsConj.refl _⟩
  · have h : ∃ a : A, w = Monoid.Coprod.inl a := by
      induction w using Monoid.Coprod.induction_on with
      | inl a => exact ⟨a, rfl⟩
      | inr b => exact ⟨1, by rw [Subsingleton.elim b 1, map_one, map_one]⟩
      | mul x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨c, rfl⟩ := hy
        exact ⟨a * c, (map_mul _ _ _).symm⟩
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha ▸ IsConj.refl _⟩

end P0071
