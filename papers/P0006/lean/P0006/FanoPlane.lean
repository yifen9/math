import B0017.Verify

namespace P0006

open B0017.Threshold Finset

set_option synthInstance.maxSize 512 in
theorem planes_subgroups :
    (∀ i : Label, ∃ P : AddSubgroup V, (P : Set V) = plane i ∧ Nat.card P = 4) ∧
    ∀ P : AddSubgroup V, Nat.card P = 4 → ∃ i, (P : Set V) = plane i := by
  have add : ∀ i x y, ortho i x → ortho i y → ortho i (x + y) := by decide +kernel
  have zero : ∀ i, ortho i 0 := by decide +kernel
  have neg : ∀ i x, ortho i x → ortho i (-x) := by decide +kernel
  have four : ∀ S ∈ (univ : Finset (Finset V)), S.card = 4 → (0 : V) ∈ S →
      (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) → ∃ i, ∀ x, x ∈ S ↔ ortho i x := by
    decide +kernel
  refine ⟨fun i => ⟨⟨⟨⟨plane i, fun hx hy => add i _ _ hx hy⟩, zero i⟩,
    fun hx => neg i _ hx⟩, rfl, plane_size i⟩, fun P h => ?_⟩
  classical
  have card : (univ.filter fun x => x ∈ P).card = 4 := by
    rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨i, hi⟩ := four _ (mem_univ _) card (by simp [P.zero_mem]) (by
    simp only [mem_filter, mem_univ, true_and]
    exact fun x hx y hy => P.add_mem hx hy)
  exact ⟨i, Set.ext fun x => by simpa [plane] using hi x⟩

theorem lem_fano (x y : Label) (ne : x ≠ y) :
    (Nat.card ↥(plane x) = 4 ∧ plane x ≠ plane y ∧ normal (point x y) ≠ 0 ∧
      plane x ∩ plane y = {0, normal (point x y)}) ∧
    (∀ z, normal (point x y) ∈ plane z ↔ (z = x ∨ z = y ∨ normal z = normal x + normal y)) ∧
    (⋂ z ∈ line (point x y), plane z) = {0, normal (point x y)} ∧
    (∃ z, ¬ (z = x ∨ z = y ∨ normal z = normal x + normal y)) ∧
    (∃ t, t ∈ plane x ∧ t ∉ plane y) ∧
    ∀ t t', t ∉ plane y → t' ∉ plane y → t + t' ∈ plane y := by
  have facts : ∀ x y : Label, x ≠ y →
      (∀ u, (ortho x u ∧ ortho y u) ↔ (u = 0 ∨ u = normal (point x y))) ∧
      (∀ z, ortho z (normal (point x y)) ↔ (z = x ∨ z = y ∨ normal z = normal x + normal y)) ∧
      (∀ u, (∀ z ∈ line (point x y), ortho z u) ↔ (u = 0 ∨ u = normal (point x y))) ∧
      (∃ z, ¬ (z = x ∨ z = y ∨ normal z = normal x + normal y)) ∧
      (∃ t, ortho x t ∧ ¬ ortho y t) ∧ ∀ t t', ¬ ortho y t → ¬ ortho y t' → ortho y (t + t') := by
    decide +kernel
  obtain ⟨a, b, c, d, e, f⟩ := facts x y ne
  refine ⟨⟨plane_size x, fun h => ne (distinct h), normal_ne _,
    Set.ext fun u => by simpa [plane] using a u⟩, b, Set.ext fun u => ?_, d, e, f⟩
  simpa [plane] using c u

theorem retained_iff_shadow_ne_bot {E : Type} [AddCommGroup E] {H : Label → AddSubgroup (W × E)}
    (al : Aligned H) (a : Label) :
    retained H a = true ↔ shadow ((line a).inf H) ≠ ⊥ := by
  have pole : ∀ (b : Label) (u : V), (∀ k ∈ line b, ortho k u) → u = 0 ∨ u = normal b := by
    decide +kernel
  rw [show retained H a = true ↔ normal a ∈ shadow ((line a).inf H) by simp [retained]]
  constructor
  · intro mem bot
    rw [bot, AddSubgroup.mem_bot] at mem
    exact normal_ne a mem
  · intro ne
    by_contra out
    apply ne
    rw [AddSubgroup.eq_bot_iff_forall]
    intro u hu
    rcases pole a u (fun k hk => projected al hu hk) with h | h
    · exact h
    · exact (out (by rwa [h] at hu)).elim

theorem lem_shadowsize {E : Type} [AddCommGroup E] {H : Label → AddSubgroup (W × E)}
    (al : Aligned H) (full : FullPairs H) :
    (∀ (s : Finset Label) (i j : Label), i ∈ s → j ∈ s → i ≠ j →
      Nat.card ↥(shadow (s.inf H)) = if ∀ k ∈ s, Accept (retained H) i j k then 2 else 1) ∧
    Nat.card ↥(shadow ((∅ : Finset Label).inf H)) = 8 ∧
    ∀ i, Nat.card ↥(shadow (({i} : Finset Label).inf H)) = 4 := by
  refine ⟨fun s i j hi hj ne => shadow_card al full hi hj ne, ?_, fun i => ?_⟩
  · rw [inf_empty, top_shadow, AddSubgroup.card_top]
    simp [Nat.card_eq_fintype_card, V]
  · rw [inf_singleton]
    change Nat.card ↥(shadow (H i) : Set V) = 4
    rw [al i, plane_size]

theorem lines_list :
    (univ.image line : Finset (Finset Label)) =
      {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}} ∧
    Function.Injective line ∧
    ∀ x y : Label, x ≠ y → ∀ z, z ∈ line (point x y) ↔
      (z = x ∨ z = y ∨ normal z = normal x + normal y) := by
  decide +kernel

end P0006
