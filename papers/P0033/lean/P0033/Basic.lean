module

public import P0033.Theorems

@[expose] public section

namespace P0033

open B0103 Finset

def normalizedPolynomials (A B : Type*) [AddCommGroup A] [AddCommGroup B] (k : ℕ) :
    AddSubgroup (A → B) where
  carrier := {P | HasDegreeAtMost k P ∧ P 0 = 0}
  add_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    show HasDegreeAtMost k (a + b) ∧ (a + b) 0 = 0
    exact ⟨ha.add hb, by rw [Pi.add_apply, ha0, hb0, add_zero]⟩
  zero_mem' := by
    show HasDegreeAtMost k (0 : A → B) ∧ (0 : A → B) 0 = 0
    exact ⟨HasDegreeAtMost.zero k, rfl⟩
  neg_mem' := by
    rintro a ⟨ha, ha0⟩
    show HasDegreeAtMost k (-a) ∧ (-a) 0 = 0
    exact ⟨ha.neg, by rw [Pi.neg_apply, ha0, neg_zero]⟩

theorem mem_normalizedPolynomials {A B : Type*} [AddCommGroup A] [AddCommGroup B] {k : ℕ}
    {P : A → B} : P ∈ normalizedPolynomials A B k ↔ HasDegreeAtMost k P ∧ P 0 = 0 :=
  Iff.rfl

theorem rootDegree_one {p n : ℕ} (e r : Fin n → ℕ) : rootDegree p e r 1 = ∑ i, r i := by
  rw [rootDegree, Finset.Ico_self, Finset.sum_empty, add_zero]

end P0033
