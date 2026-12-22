import B0017.Verify

namespace P0006

open Finset

abbrev Bits4 := Fin 2 × Fin 2 × Fin 2 × Fin 2

def closedSets (k : ℕ) : Finset (Finset Bits4) :=
  ((univ.erase 0).powersetCard k).filter fun T =>
    ∀ x ∈ insert 0 T, ∀ y ∈ insert 0 T, x + y ∈ insert 0 T

theorem card_subgroups (k : ℕ) :
    Nat.card {H : AddSubgroup Bits4 // Nat.card H = k + 1} = (closedSets k).card := by
  have iff (T : Finset Bits4) : T ∈ closedSets k ↔ (T ⊆ univ.erase 0 ∧ T.card = k) ∧
      ∀ x ∈ insert 0 T, ∀ y ∈ insert 0 T, x + y ∈ insert 0 T := by
    rw [closedSets, mem_filter, mem_powersetCard]
  classical
  have two : ∀ x : Bits4, -x = x := by decide +kernel
  have mem (H : AddSubgroup Bits4) (x : Bits4) :
      x ∈ insert 0 ((univ.filter (· ∈ H)).erase 0) ↔ x ∈ H := by
    rw [insert_erase (mem_filter.mpr ⟨mem_univ 0, H.zero_mem⟩), mem_filter]
    exact and_iff_right (mem_univ x)
  have zero {T : Finset Bits4} (hT : T ∈ closedSets k) : (0 : Bits4) ∉ T := fun h =>
    (mem_erase.mp (((iff T).mp hT).1.1 h)).1 rfl
  let sub (T : closedSets k) : AddSubgroup Bits4 :=
    { carrier := {x | x ∈ insert 0 T.1}
      add_mem' := fun {a b} ha hb => ((iff T.1).mp T.2).2 a ha b hb
      zero_mem' := mem_insert_self 0 T.1
      neg_mem' := fun {x} hx => by rwa [two x] }
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun H => ⟨(univ.filter (· ∈ H.1)).erase 0, (iff _).mpr
        ⟨⟨erase_subset_erase 0 (subset_univ _), ?_⟩,
          fun x hx y hy =>
            (mem H.1 _).mpr (H.1.add_mem ((mem H.1 x).mp hx) ((mem H.1 y).mp hy))⟩⟩
      invFun := fun T => ⟨sub T, ?_⟩
      left_inv := fun H => Subtype.ext (AddSubgroup.ext fun x => mem H.1 x)
      right_inv := fun T => Subtype.ext ?_ }
  · have c : (univ.filter (· ∈ H.1)).card = Nat.card H.1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ 0, H.1.zero_mem⟩), c, H.2, Nat.add_sub_cancel]
  · show Nat.card ↥(insert 0 T.1) = k + 1
    rw [Nat.card_eq_finsetCard, card_insert_of_notMem (zero T.2), ((iff T.1).mp T.2).1.2]
  · ext x
    rw [mem_erase, mem_filter]
    constructor
    · rintro ⟨ne, -, h⟩
      exact (mem_insert.mp (h : x ∈ insert 0 T.1)).resolve_left ne
    · intro h
      exact ⟨fun e => zero T.2 (by rwa [e] at h), mem_univ x,
        (mem_insert_of_mem h : x ∈ insert 0 T.1)⟩

theorem four_copies :
    Nat.card {H : AddSubgroup Bits4 // Nat.card H = 4} = 35 ∧
    ((1, 1, 0, 0) * (1, 0, 1, 0) : Bits4) ∉
      ({0, (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)} : Finset Bits4) :=
  ⟨(card_subgroups 3).trans (by decide +kernel), by decide +kernel⟩

end P0006
