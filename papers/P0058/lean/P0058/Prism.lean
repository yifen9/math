module

public import P0058.Spectra

@[expose] public section

noncomputable section

namespace P0058

open B0178 B0178.PrismPoint

def prismFamily (N l : ℕ) : Set (Finset (PrismPoint N l)) :=
  {s | s = {P, B, A} ∨ s = {X1, B, A} ∨ s = {P, B, X1} ∨ s = {P, B, Z0} ∨ s = {P, A, Z0} ∨
    (∃ (c : Fin 2) (i : Fin (prismSize N)), s = {P, B, xVertex c i}) ∨
    (∃ (c : Fin 2) (i : Fin (prismSize N)), s = {P, A, edge c i}) ∨
    ∃ (c : Fin 2) (i : Fin (prismSize N)), i.val % 2 = 1 ∧ s = {P, B, edge c i}}

theorem hasPrismBases_iff {N l : ℕ} (S : Set (Finset (PrismPoint N l))) :
    HasPrismBases S ↔ (∀ s ∈ S, (prismMatroid N l).IsBase ↑s) ∧ prismFamily N l ⊆ S := by
  constructor
  · intro h
    refine ⟨h.subset, ?_⟩
    rintro s (rfl | rfl | rfl | rfl | rfl | ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, i, hi, rfl⟩)
    exacts [h.frame, h.unit, h.unit_left, h.origin_left, h.origin_right, h.vertex c i,
      h.edge_right c i, h.edge_left c i hi]
  · rintro ⟨h1, h2⟩
    have hm (s : Finset (PrismPoint N l)) (hs : s ∈ prismFamily N l) : s ∈ S := h2 hs
    exact ⟨h1, hm {P, B, A} (Or.inl rfl), hm {X1, B, A} (Or.inr (Or.inl rfl)),
      hm {P, B, X1} (Or.inr (Or.inr (Or.inl rfl))),
      hm {P, B, Z0} (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hm {P, A, Z0} (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      fun c i => hm {P, B, xVertex c i}
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, i, rfl⟩)))))),
      fun c i => hm {P, A, edge c i}
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, i, rfl⟩))))))),
      fun c i hi => hm {P, B, edge c i}
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, i, hi, rfl⟩)))))))⟩

theorem cor_prism_bases {N l : ℕ} :
    (∀ S : Set (Finset (PrismPoint N l)), prismFamily N l ⊆ S →
      (∀ s ∈ S, (prismMatroid N l).IsBase ↑s) →
        ∀ p ∈ linearCharacteristicSetOfBases S, p ∣ N ∧ (N ≠ 0 → p.Prime)) ∧
    (2 ≤ l → ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
      (ν : Finset (PrismPoint N l) → R), IsMatroidValuation (prismMatroid N l) ν →
        ∃ a, prismFamily N l ⊆ initialBases (prismMatroid N l) ν a) := by
  refine ⟨fun S hD hS p hp => ?_, fun hl R _ _ _ ν hν => ?_⟩
  · have hd := ((hasPrismBases_iff S).2 ⟨hS, hD⟩).dvd_of_mem hp
    exact ⟨hd, fun hN => prime_of_mem_linearCharacteristicSetOfBases hp hN hd⟩
  · obtain ⟨a, ha⟩ := exists_hasPrismBases hν hl
    exact ⟨a, ((hasPrismBases_iff _).1 ha).2⟩

theorem cor_construction {N l : ℕ} (hN : N ≠ 0) (hl : l.Prime) (hlt : N < l)
    (hs : Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1) :
    (prismMatroid N l).E = Set.univ ∧ IsSimpleRankThree (prismMatroid N l) ∧
      HasCharacteristicSets (prismMatroid N l) {p | p.Prime ∧ p ∣ N} {p | p.Prime ∧ p ∣ N}
        {p | p.Prime ∧ p ∣ N} {p | p.Prime ∧ p ∣ N} ∧
      ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
        (ν : Finset (PrismPoint N l) → R), IsMatroidValuation (prismMatroid N l) ν →
          ∃ a, linearCharacteristicSetOfBases (initialBases (prismMatroid N l) ν a) ⊆
            {p | p.Prime ∧ p ∣ N} := by
  have hL : linearCharacteristicSet (prismMatroid N l) = {p | p.Prime ∧ p ∣ N} := by
    refine subset_antisymm (linearCharacteristicSet_prismMatroid_subset hN) ?_
    rintro p ⟨hp, hd⟩
    exact mem_linearCharacteristicSet_prismMatroid hp hd hl
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd).trans_lt hlt).ne hs
  have hS : ∀ S : Set (Finset (PrismPoint N l)), prismFamily N l ⊆ S →
      (∀ s ∈ S, (prismMatroid N l).IsBase ↑s) →
        linearCharacteristicSetOfBases S ⊆ {p | p.Prime ∧ p ∣ N} := fun S hD hS p hp =>
    (fun h => ⟨h.2 hN, h.1⟩) (cor_prism_bases.1 S hD hS p hp)
  refine ⟨prismMatroid_ground, isSimpleRankThree_prismMatroid,
    cor_fixed_family prismMatroid_ground (fun _ h => h.1) hL (prismFamily N l)
      (fun ν hν => cor_prism_bases.2 hl.two_le ℤ ν hν) hS, fun R _ _ _ ν hν => ?_⟩
  obtain ⟨a, ha⟩ := cor_prism_bases.2 hl.two_le R ν hν
  exact ⟨a, hS _ ha fun _ hs => hs.1⟩

theorem cor_construction_exists (N : ℕ) :
    ∃ l : ℕ, l.Prime ∧ N < l ∧
      Fintype.card (PrismPoint N l) ^ 3 * ((l - 1).sqrt + 1) < l - 1 :=
  exists_prime_prismPoint_bound N N

theorem cor_empty :
    Fintype.card (PrismPoint 1 2) = 102 ∧
    ∃ M : Matroid (Fin 102), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M ∅ ∅ ∅ ∅ ∧
      ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
        (ν : Finset (Fin 102) → R), IsMatroidValuation M ν →
          ∃ a : Fin 102 → R, linearCharacteristicSetOfBases (initialBases M ν a) = ∅ :=
  ⟨card_prismPoint_one_two, emptyInitialCharacteristicSet⟩

end P0058
