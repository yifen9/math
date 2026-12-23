module

public import B0065.Verify

public section

namespace P0012Abelian

open B0041.Statements B0065.Statements

universe u

theorem thm_abelian_upper : ∀ m l : ℕ, 2 ≤ m → ∀ q : Fin l → ℕ, (∀ ν, 1 ≤ q ν) → ∃ C : ℕ,
    ∀ (n : ℕ) (s : Fin (m + l) → Equiv.Perm (Fin n)),
      ∃ t : Fin (m + l) → Equiv.Perm (Fin n), SatisfiesRelations q t ∧
        changeCount s t ^ m ≤ C * n ^ (m - 1) * relatorCount q s :=
  B0065.R0137

theorem thm_abelian_linear : ∀ m l : ℕ, m ≤ 1 → ∀ q : Fin l → ℕ, (∀ ν, 1 ≤ q ν) → ∃ C : ℕ,
    ∀ (n : ℕ) (s : Fin (m + l) → Equiv.Perm (Fin n)),
      ∃ t : Fin (m + l) → Equiv.Perm (Fin n), SatisfiesRelations q t ∧
        changeCount s t ≤ C * relatorCount q s :=
  B0065.R0138

theorem thm_abelian_lower : ∀ m l k : ℕ, 2 ≤ m → 2 ≤ k → ∀ q : Fin l → ℕ,
    ∃ s : Fin (m + l) → Equiv.Perm {x : Fin m → ZMod k // x ≠ 0},
      (∀ i x, (s (Fin.castAdd l i) x).1 = skipShift i x.1) ∧ (∀ ν, s (Fin.natAdd m ν) = 1) ∧
      relatorCount q s = 3 * m.choose 2 ∧
      ∀ t : Fin (m + l) → Equiv.Perm {x : Fin m → ZMod k // x ≠ 0}, SatisfiesRelations q t →
        k ^ (m - 1) ≤ 8 * (m + 1) * changeCount s t :=
  B0065.R0139

theorem thm_flexible : ∀ k d : ℕ, 1 ≤ k →
    ∃ s : Fin (d + 2) → Equiv.Perm (ZMod (2 * k) × ZMod (2 * k) × ZMod 2),
      (∀ p, s 0 p = (p.1 + 1, p.2.1, p.2.2)) ∧
      (∀ p, s 1 p = (p.1, p.2.1 + 1, p.2.2 + if p.2.1 = -1 ∧ p.1.val < k then 1 else 0)) ∧
      (∀ i : Fin (d + 2), 2 ≤ i.val → s i = 1) ∧
      defectCount s = 4 ∧
      ∀ (Y : Type u) (ι : ZMod (2 * k) × ZMod (2 * k) × ZMod 2 ↪ Y)
        (t : Fin (d + 2) → Equiv.Perm Y), PairwiseCommuting t →
          2 * k ≤ Nat.card {p : Fin (d + 2) × (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) //
            ι (s p.1 p.2) ≠ t p.1 (ι p.2)} :=
  B0065.R0140

theorem cor_relators_zero {X : Type*} [Finite X] (m : ℕ) (q : Fin 0 → ℕ)
    (s t : Fin (m + 0) → Equiv.Perm X) :
      relatorCount q s = defectCount s ∧ (SatisfiesRelations q t ↔ PairwiseCommuting t) := by
  refine ⟨?_, ?_⟩
  · simp [relatorCount, torsionCount]
  · simp [SatisfiesRelations]

end P0012Abelian
