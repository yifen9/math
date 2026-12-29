module

public import P0052.Theorems

@[expose] public section

namespace P0052

open B0163.Statements Matrix

universe u v

theorem torsion_eq_bot_of_free (Γ : Type*) [AddCommGroup Γ] [Module.Free ℤ Γ] :
    AddCommGroup.torsion Γ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hx
  have h : (n : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hnx
  rcases smul_eq_zero.1 h with h | h
  · omega
  · exact (AddSubgroup.mem_bot).2 h

theorem natCard_torsion_free (k : Type*) [Field k] (Γ : Type*) [AddCommGroup Γ]
    [Module.Free ℤ Γ] : (Nat.card (AddCommGroup.torsion Γ) : k) ≠ 0 := by
  rw [torsion_eq_bot_of_free Γ, AddSubgroup.card_bot, Nat.cast_one]
  exact one_ne_zero

theorem cor_free (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type v) [AddCommGroup Γ]
    [Module.Free ℤ Γ] [Module.Finite ℤ Γ] : AddLinearRankStable k Γ 49538 := by
  have : AddGroup.FG Γ := Module.Finite.iff_addGroup_fg.1 inferInstance
  exact (thm_abelian.1 k Γ).2 (natCard_torsion_free k Γ)

theorem cor_int_power (k : Type u) [Field k] [IsAlgClosed k] (d r : ℕ) (f : ℤ → GL (Fin d) k)
    (hf : ∀ x y, ((f (x + y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) :
    ∃ U : GL (Fin d) k, ∀ j : ℤ,
      ((f j : Matrix (Fin d) (Fin d) k) - (U ^ j : GL (Fin d) k)).rank ≤ 49538 * r := by
  obtain ⟨ρ, hρ⟩ := cor_free.{u, 0} k ℤ d r f hf
  refine ⟨ρ (Multiplicative.ofAdd 1), fun j => ?_⟩
  have e : ρ (Multiplicative.ofAdd j) = ρ (Multiplicative.ofAdd 1) ^ j := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [← e]
  exact hρ j

end P0052
