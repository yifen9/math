module

public import P0058.Size

@[expose] public section

noncomputable section

namespace P0058

open B0178

theorem linearCharacteristicSetOfBases_map_subset {α β : Type} (e : α ≃ β) (S : Set (Finset β)) :
    linearCharacteristicSetOfBases S ⊆
      linearCharacteristicSetOfBases {B : Finset α | B.map e.toEmbedding ∈ S} := by
  rintro p ⟨K, _, m, u, rfl, hu⟩
  refine ⟨K, inferInstance, m, u ∘ e, rfl, fun B => ?_⟩
  show B.map e.toEmbedding ∈ S ↔ _
  rw [hu, Finset.coe_map, Equiv.coe_toEmbedding, Set.image_image, e.surjective.range_comp]
  exact and_congr (linearIndepOn_image_iff e.injective u ↑B) Iff.rfl

theorem exists_family_witness {N l : ℕ} (hN : N ≠ 0) (hl : 2 ≤ l)
    (h : linearCharacteristicSet (prismMatroid N l) = {p | p.Prime ∧ p ∣ N}) :
    ∃ (M : Matroid (Fin (Fintype.card (PrismPoint N l))))
      (D : Set (Finset (Fin (Fintype.card (PrismPoint N l))))),
      M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M {p | p.Prime ∧ p ∣ N} {p | p.Prime ∧ p ∣ N}
        {p | p.Prime ∧ p ∣ N} {p | p.Prime ∧ p ∣ N} ∧
      (∀ B ∈ D, M.IsBase ↑B) ∧
      (∀ S, D ⊆ S → S ⊆ {B | M.IsBase ↑B} →
        linearCharacteristicSetOfBases S ⊆ {p | p.Prime ∧ p ∣ N}) ∧
      ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
        (ν : Finset (Fin (Fintype.card (PrismPoint N l))) → R), IsMatroidValuation M ν →
          ∃ a, D ⊆ initialBases M ν a := by
  let e := Fintype.equivFin (PrismPoint N l)
  have he : ((prismMatroid N l).mapEquiv e).E = Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, prismMatroid_ground, Set.image_univ, e.surjective.range_eq]
  refine ⟨_, (prismFamily N l).image (fun s => s.map e.toEmbedding), he,
    isSimpleRankThree_prismMatroid.mapEquiv e,
    hasCharacteristicSets_of_initialBases he (fun _ hp => hp.1)
      ((linearCharacteristicSet_mapEquiv _ e).trans h) (exists_initialBases_prismMatroid e hN hl),
    ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (isBase_mapEquiv_map_iff e s).2 (((hasPrismBases_iff _).1 hasPrismBases_isBase).2 hs)
  · intro S hD hS p hp
    have hp' := linearCharacteristicSetOfBases_map_subset e S hp
    obtain ⟨hd, hpr⟩ := cor_prism_bases.1 _ (fun s hs => hD ⟨s, hs, rfl⟩)
      (fun s hs => (isBase_mapEquiv_map_iff e s).1 (hS hs)) p hp'
    exact ⟨hpr hN, hd⟩
  · intro R _ _ _ ν hν
    obtain ⟨a, ha⟩ := cor_prism_bases.2 hl R _ (hν.of_mapEquiv e)
    refine ⟨a ∘ e.symm, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (mem_initialBases_mapEquiv_iff e a s).2 (ha hs)

theorem thm_family : ∀ c : Set ℕ, c.Finite → c ⊆ primes →
    ∃ (n : ℕ) (M : Matroid (Fin n)) (D : Set (Finset (Fin n))), (c = ∅ → n = 102) ∧
      M.E = Set.univ ∧ IsSimpleRankThree M ∧ HasCharacteristicSets M c c c c ∧
      (∀ B ∈ D, M.IsBase ↑B) ∧
      (∀ S, D ⊆ S → S ⊆ {B | M.IsBase ↑B} → linearCharacteristicSetOfBases S ⊆ c) ∧
      ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
        (ν : Finset (Fin n) → R), IsMatroidValuation M ν →
          ∃ a : Fin n → R, D ⊆ initialBases M ν a := by
  intro c hc hp
  obtain ⟨hN0, hc'⟩ := prime_divisors_prod hc hp
  by_cases h0 : c = ∅
  · subst h0
    have hL : linearCharacteristicSet (prismMatroid 1 2) = {p | p.Prime ∧ p ∣ 1} := by
      refine subset_antisymm (linearCharacteristicSet_prismMatroid_subset one_ne_zero) ?_
      rw [empty_prime_divisors]
      exact Set.empty_subset _
    obtain ⟨M, D, rest⟩ := exists_family_witness one_ne_zero le_rfl hL
    rw [empty_prime_divisors] at rest
    exact ⟨_, M, D, fun _ => card_prismPoint_one_two, rest⟩
  · obtain ⟨l, hl, hlt, hs⟩ := cor_construction_exists (∏ p ∈ hc.toFinset, p)
    obtain ⟨-, -, hs', -⟩ := cor_construction hN0 hl hlt hs
    obtain ⟨M, D, rest⟩ := exists_family_witness hN0 hl.two_le hs'.1
    rw [hc'] at rest
    exact ⟨_, M, D, fun h => absurd h h0, rest⟩

end P0058
