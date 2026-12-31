module

public import P0062.Theorems

public section

namespace P0062

open B0177

universe u

theorem rankOf_pow_antitone {R : Type u} [Ring R] (r : SylvesterRank R) (x : R) {b c : ℕ}
    (hbc : b ≤ c) : r.rankOf (x ^ c) ≤ r.rankOf (x ^ b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbc
  rw [pow_add]
  exact r.rankOf_mul_le _ _

theorem cor_regular_iff_pow {R : Type u} [Ring R] (r : SylvesterRank R) {a : ℕ} (ha : 2 ≤ a) :
    r.IsRegular ↔ ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ a) = r.rankOf (p : R) := by
  constructor
  · intro hr p _
    have hk : ∀ k : ℕ, r.rankOf ((p : R) ^ (2 ^ k)) = r.rankOf (p : R) := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_one]
      | succ k ih =>
        have hs := hr.rankOf_natCast_sq (p ^ 2 ^ k)
        push_cast at hs
        rw [pow_succ 2 k, pow_mul, hs, ih]
    refine le_antisymm ?_ ?_
    · simpa using rankOf_pow_antitone r (p : R) (show 1 ≤ a by omega)
    · calc r.rankOf (p : R) = r.rankOf ((p : R) ^ (2 ^ a)) := (hk a).symm
        _ ≤ r.rankOf ((p : R) ^ a) := rankOf_pow_antitone r (p : R) Nat.lt_two_pow_self.le
  · intro h
    rw [regularRankCriterion R r]
    intro p hp
    refine le_antisymm ?_ ?_
    · simpa using rankOf_pow_antitone r (p : R) (show 1 ≤ 2 by omega)
    · calc r.rankOf (p : R) = r.rankOf ((p : R) ^ a) := (h p hp).symm
        _ ≤ r.rankOf ((p : R) ^ 2) := rankOf_pow_antitone r (p : R) ha

end P0062
